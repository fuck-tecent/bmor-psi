import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

namespace KcSatheSieveI

open Finset

-- === 1. Twin prime constant C₂ and finite Euler product ===

private noncomputable def twinF (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

private noncomputable def C2 : ℝ :=
  ∏' p : ℕ, twinF p

private noncomputable def logTwin (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2) else 0

private lemma twinF_pos (p : ℕ) : 0 < twinF p := by
  unfold twinF
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · norm_num

private lemma exp_logTwin (p : ℕ) : Real.exp (logTwin p) = twinF p := by
  unfold logTwin twinF
  split_ifs with h
  · have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
      have := twinF_pos p; unfold twinF at this; simp only [h] at this; exact this
    exact Real.exp_log hpos
  · exact Real.exp_zero

private lemma twinF_inv_eq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    (twinF p)⁻¹ = 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  unfold twinF
  simp only [hp, hp2, and_self, ↓reduceIte]
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
  have h1 : ((p : ℝ) - 1) ≠ 0 := by linarith
  have h2 : ((p : ℝ) - 2) ≠ 0 := by linarith
  have h3 : (p : ℝ) ≠ 0 := by linarith
  have h4 : 1 - 1 / ((p : ℝ) - 1) ^ 2 = (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 := by
    field_simp; ring
  rw [h4, inv_div]
  field_simp; ring

private lemma summable_logTwin : Summable logTwin := by
  have hdom : Summable (fun p : ℕ => (8 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 8
  refine Summable.of_norm_bounded hdom fun p => ?_
  unfold logTwin
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have hppos : 0 < (p : ℝ) := by linarith
    set u : ℝ := 1 / ((p : ℝ) - 1) ^ 2
    have hu_pos : 0 < u := by positivity
    have hu_le : u ≤ 1 / 4 := by
      dsimp [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h1mu_pos : 0 < 1 - u := by linarith
    have hlog_neg : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1mu_pos.le (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_neg]
    have hinv_le : -Real.log (1 - u) ≤ (1 - u)⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
    have hfrac_le : (1 - u)⁻¹ - 1 ≤ 2 * u := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' h1mu_pos]
      nlinarith
    have h2u_le : 2 * u ≤ 8 * (1 / (p : ℝ) ^ 2) := by
      dsimp [u]
      rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · simp only [norm_zero]; positivity

private lemma C2_pos_and_tendsto :
    0 < C2 ∧ Filter.Tendsto
      (fun M : ℕ => ∏ p ∈ (Finset.range M).filter (fun p => Nat.Prime p ∧ 2 < p),
        (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))))
      Filter.atTop (nhds C2⁻¹) := by
  have hsum := summable_logTwin.hasSum
  have hprod : HasProd twinF (Real.exp (∑' p, logTwin p)) := by
    have hcomp := Real.continuous_exp.continuousAt.tendsto.comp hsum
    have heq : (fun s : Finset ℕ => Real.exp (∑ p ∈ s, logTwin p)) =
        (fun s : Finset ℕ => ∏ p ∈ s, twinF p) := by
      funext s; rw [Real.exp_sum]; exact Finset.prod_congr rfl fun p _ => exp_logTwin p
    rw [Function.comp_def, heq] at hcomp
    exact hcomp
  have hC2eq : C2 = Real.exp (∑' p, logTwin p) := hprod.tprod_eq
  have hC2pos : 0 < C2 := by rw [hC2eq]; exact Real.exp_pos _
  refine ⟨hC2pos, ?_⟩
  have hrange : Filter.Tendsto (fun M : ℕ => ∏ p ∈ Finset.range M, twinF p) Filter.atTop (nhds C2) := by
    rw [hC2eq]
    exact hprod.comp Filter.tendsto_finset_range
  have hinv := hrange.inv₀ hC2pos.ne'
  refine hinv.congr fun M => ?_
  have hfilt : ∏ p ∈ Finset.range M, twinF p =
      ∏ p ∈ (Finset.range M).filter (fun p => Nat.Prime p ∧ 2 < p), twinF p := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ => ?_
    unfold twinF
    split_ifs <;> rfl
  rw [hfilt, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := (Finset.mem_filter.mp hp).2
  exact twinF_inv_eq hp'.1 hp'.2

-- === 2. Arithmetic weights and finite Euler products over divisors ===

private noncomputable def w (d : ℕ) : ℝ :=
  (1 : ℝ) / ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)

private noncomputable def h (d : ℕ) : ℝ :=
  w d / (d : ℝ)

private lemma prime_ge_three_of_odd {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have h2 := hpr.two_le
  by_contra hlt
  have hp2 : p = 2 := by omega
  subst hp2
  exact Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr hdvd)

private lemma w_pos_of_odd {d : ℕ} (hd : Odd d) : 0 < w d := by
  unfold w
  refine div_pos one_pos (Finset.prod_pos fun p hp => ?_)
  have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_ge_three_of_odd hd hp
  linarith

private lemma w_eq_prod (d : ℕ) : w d = ∏ p ∈ d.primeFactors, ((1 : ℝ) / ((p : ℝ) - 2)) := by
  unfold w; rw [Finset.prod_div_distrib, Finset.prod_const_one]

private lemma w_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    w (a * b) = w a * w b := by
  rw [w_eq_prod, w_eq_prod, w_eq_prod, Nat.primeFactors_mul ha hb,
    Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]

private lemma w_prime {p : ℕ} (hp : p.Prime) : w p = 1 / ((p : ℝ) - 2) := by
  rw [w_eq_prod, hp.primeFactors, Finset.prod_singleton]

private lemma w_one : w 1 = 1 := by
  unfold w; simp

private lemma h_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    h (a * b) = h a * h b := by
  unfold h; rw [w_mul_of_coprime ha hb hcop, Nat.cast_mul]; ring

private lemma h_prime {p : ℕ} (hp : p.Prime) : h p = 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  unfold h; rw [w_prime hp, div_div, mul_comm]

private lemma h_one : h 1 = 1 := by
  unfold h; rw [w_one]; norm_num

private lemma prod_primes_squarefree {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) ∧ (∏ p ∈ s, p) ≠ 0 ∧ (∏ p ∈ s, p).primeFactors = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : a.Prime := hs a (Finset.mem_insert_self a t)
    obtain ⟨hsqt, hnet, hpft⟩ := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' := hs q (Finset.mem_insert_of_mem hq)
      exact (Nat.coprime_primes ha hq').mpr (fun heq => hat (heq ▸ hq))
    rw [Finset.prod_insert hat]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨ha.squarefree, hsqt⟩,
      mul_ne_zero ha.ne_zero hnet, ?_⟩
    rw [Nat.primeFactors_mul ha.ne_zero hnet, ha.primeFactors, hpft, Finset.singleton_union]

private lemma sum_divisors_mul_of_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hfmul : ∀ a b, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → f (a * b) = f a * f b) :
    ∑ d ∈ (∏ p ∈ s, p).divisors, f d = ∏ p ∈ s, (1 + f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf1]
  | insert a t hat ih =>
    have ha : a.Prime := hs a (Finset.mem_insert_self a t)
    have ht_pr : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    obtain ⟨_, hnet, _⟩ := prod_primes_squarefree ht_pr
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes ha (ht_pr q hq)).mpr (fun heq => hat (heq ▸ hq))
    have hdivs : (a * ∏ p ∈ t, p).divisors =
        (∏ p ∈ t, p).divisors ∪ ((∏ p ∈ t, p).divisors).image (a * ·) := by
      ext d; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨hd, _⟩
        by_cases had : a ∣ d
        · right
          rcases had with ⟨u, rfl⟩
          have hu : u ∣ ∏ p ∈ t, p := (mul_dvd_mul_iff_left ha.ne_zero).mp hd
          exact ⟨u, ⟨hu, hnet⟩, rfl⟩
        · left
          exact ⟨(ha.coprime_iff_not_dvd.mpr had).symm.dvd_of_dvd_mul_left hd, hnet⟩
      · rintro (⟨hd, _⟩ | ⟨u, ⟨hu, _⟩, rfl⟩)
        · exact ⟨hd.trans (dvd_mul_left _ _), mul_ne_zero ha.ne_zero hnet⟩
        · exact ⟨mul_dvd_mul_left a hu, mul_ne_zero ha.ne_zero hnet⟩
    have hdisj : Disjoint (∏ p ∈ t, p).divisors (((∏ p ∈ t, p).divisors).image (a * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hd2
      have hda : a ∣ ∏ p ∈ t, p := (dvd_mul_right a u).trans (Nat.dvd_of_mem_divisors hd1)
      have h1 : a ∣ 1 := Nat.dvd_gcd (dvd_refl a) hda |>.trans (by rw [hcop.gcd_eq_one])
      exact ha.not_isUnit (isUnit_of_dvd_one h1)
    rw [Finset.prod_insert hat, Finset.prod_insert hat, hdivs, Finset.sum_union hdisj,
      Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left ha.pos h)]
    have hsum_img : ∑ x ∈ (∏ p ∈ t, p).divisors, f (a * x) =
        f a * ∑ x ∈ (∏ p ∈ t, p).divisors, f x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      exact hfmul a x ha.ne_zero (Nat.pos_of_mem_divisors hx).ne'
        (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hx))
    rw [hsum_img, ih ht_pr]; ring

private lemma totient_of_squarefree {d : ℕ} (hsq : Squarefree d) (_hd : d ≠ 0) :
    (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
  have hprod_eq : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  suffices ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ((∏ p ∈ s, p).totient : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) by
    conv_lhs => rw [← hprod_eq]
    exact this d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : a.Prime := hs a (Finset.mem_insert_self a t)
    have ht_pr : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes ha (ht_pr q hq)).mpr (fun heq => hat (heq ▸ hq))
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Nat.totient_mul hcop, Nat.cast_mul,
      Nat.totient_prime ha, Nat.cast_sub ha.one_le, Nat.cast_one, ih ht_pr]

private lemma totient_eq_sum_w_inv {d : ℕ} (hd : Odd d) (hsq : Squarefree d) :
    (d.totient : ℝ) = ∑ r ∈ d.divisors, (w r)⁻¹ := by
  have hd0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd
  have hprod_eq : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  rw [totient_of_squarefree hsq hd0]
  conv_rhs => rw [← hprod_eq]
  rw [sum_divisors_mul_of_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun r => (w r)⁻¹) (by rw [w_one, inv_one])
    (fun a b ha hb hcop => by rw [w_mul_of_coprime ha hb hcop, mul_inv])]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  rw [w_prime hpr, one_div, inv_inv]; ring

private lemma w_mul_totient_eq_sum_w {d : ℕ} (hd : Odd d) (hsq : Squarefree d) :
    w d * (d.totient : ℝ) = ∑ a ∈ d.divisors, w a := by
  have hd0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd
  have hprod_eq : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  rw [w_eq_prod, totient_of_squarefree hsq hd0, ← Finset.prod_mul_distrib]
  conv_rhs => rw [← hprod_eq]
  rw [sum_divisors_mul_of_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)
    w w_one (fun a b ha hb hcop => w_mul_of_coprime ha hb hcop)]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_ge_three_of_odd hd hp
  rw [w_prime hpr]
  have hne : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp; ring

-- === 3. Lower bound on G₁(z) via rad(d * n) = k ===

private def SqfOddLt (z : ℕ) : Finset ℕ :=
  (Finset.range z).filter (fun k => Odd k ∧ Squarefree k)

private def rad (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p

private lemma rad_odd_sqf {m : ℕ} (hm : Odd m) :
    Odd (rad m) ∧ Squarefree (rad m) ∧ rad m ∣ m ∧ rad m ≤ m := by
  have hm0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm
  have hpr : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  obtain ⟨hsq, hne, _⟩ := prod_primes_squarefree hpr
  have hdvd : rad m ∣ m := Nat.prod_primeFactors_dvd m
  have hodd : Odd (rad m) := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    exact Nat.not_even_iff_odd.mpr hm (hev.trans_dvd hdvd)
  exact ⟨hodd, hsq, hdvd, Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd⟩

private lemma rad_mul_eq_iff {d n k : ℕ} (hd : Odd d) (hdsq : Squarefree d)
    (hn : Odd n) (_hk : Odd k) (hksq : Squarefree k) :
    rad (d * n) = k → d ∣ k ∧ n.primeFactors ⊆ k.primeFactors ∧
      ∀ p ∈ k.primeFactors, ¬(p ∣ d) → 1 ≤ n.factorization p := by
  intro hrad
  have hd0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd
  have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
  have hpf_rad : (rad (d * n)).primeFactors = (d * n).primeFactors :=
    (prod_primes_squarefree (fun p hp => Nat.prime_of_mem_primeFactors hp)).2.2
  have hpf_eq : d.primeFactors ∪ n.primeFactors = k.primeFactors := by
    rw [← Nat.primeFactors_mul hd0 hn0, ← hpf_rad, hrad]
  have hd_sub : d.primeFactors ⊆ k.primeFactors := by
    rw [← hpf_eq]; exact Finset.subset_union_left
  have hn_sub : n.primeFactors ⊆ k.primeFactors := by
    rw [← hpf_eq]; exact Finset.subset_union_right
  have hd_dvd_k : d ∣ k := by
    rw [← Nat.prod_primeFactors_of_squarefree hdsq, ← Nat.prod_primeFactors_of_squarefree hksq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hd_sub
  refine ⟨hd_dvd_k, hn_sub, fun p hpk hnd => ?_⟩
  rw [← hpf_eq, Finset.mem_union] at hpk
  rcases hpk with hpd | hpn
  · exact absurd (Nat.dvd_of_mem_primeFactors hpd) hnd
  · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))

private lemma geom_sum_le_inv {p : ℕ} (hp : 2 ≤ p) (z : ℕ) :
    ∑ a ∈ Finset.range z, ((p : ℝ)⁻¹) ^ a ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hr_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1 : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  rw [geom_sum_eq hr_lt.ne]
  have hnum : 0 ≤ ((p : ℝ)⁻¹) ^ z := by positivity
  have hle : (((p : ℝ)⁻¹) ^ z - 1) / ((p : ℝ)⁻¹ - 1) = (1 - ((p : ℝ)⁻¹) ^ z) / (1 - (p : ℝ)⁻¹) := by
    rw [← neg_sub 1 (((p : ℝ)⁻¹) ^ z), ← neg_sub 1 ((p : ℝ)⁻¹), neg_div_neg_eq]
  rw [hle]
  have h2 : (1 - ((p : ℝ)⁻¹) ^ z) / (1 - (p : ℝ)⁻¹) ≤ 1 / (1 - (p : ℝ)⁻¹) :=
    div_le_div_of_nonneg_right (by linarith) h1.le
  have h3 : 1 / (1 - (p : ℝ)⁻¹) = (p : ℝ) / ((p : ℝ) - 1) := by
    have hne : (p : ℝ) ≠ 0 := by linarith
    have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  linarith

private lemma geom_sum_ico_le {p : ℕ} (hp : 2 ≤ p) (z : ℕ) :
    ∑ a ∈ Finset.Ico 1 z, ((p : ℝ)⁻¹) ^ a ≤ 1 / ((p : ℝ) - 1) := by
  by_cases hz : z ≤ 1
  · have : Finset.Ico 1 z = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have : 0 < (p : ℝ) - 1 := by linarith
    positivity
  · have hshift : Finset.Ico 1 z = (Finset.range (z - 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext a; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨a - 1, by omega, by omega⟩
      · rintro ⟨b, hb, rfl⟩; omega
    rw [hshift, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, pow_succ']
    rw [← Finset.mul_sum]
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hle := mul_le_mul_of_nonneg_left (geom_sum_le_inv hp (z - 1)) (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
    have heq : (p : ℝ)⁻¹ * ((p : ℝ) / ((p : ℝ) - 1)) = 1 / ((p : ℝ) - 1) := by
      have hne : (p : ℝ) ≠ 0 := by linarith
      field_simp
    linarith

private lemma fiber_sum_le_w {k z : ℕ} (hk : Odd k) (hksq : Squarefree k) :
    ∑ d ∈ k.divisors, h d *
      ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z ∧ rad (d * n) = k), (1 : ℝ) / (n : ℝ) ≤
      w k := by
  classical
  have hk0 : k ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hk
  -- First bound inner sum for each d | k
  have hinner : ∀ d ∈ k.divisors,
      ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z ∧ rad (d * n) = k), (1 : ℝ) / (n : ℝ) ≤
        ∏ p ∈ k.primeFactors, if p ∣ d then (p : ℝ) / ((p : ℝ) - 1) else 1 / ((p : ℝ) - 1) := by
    intro d hd
    have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
    have hd_odd : Odd d := by
      by_contra hev; rw [Nat.not_odd_iff_even] at hev
      exact Nat.not_even_iff_odd.mpr hk (hev.trans_dvd hdk)
    have hd_sq : Squarefree d := hksq.squarefree_of_dvd hdk
    set Fset := (Finset.range z).filter (fun n => Odd n ∧ d * n < z ∧ rad (d * n) = k)
    let box : Finset (k.primeFactors → ℕ) :=
      Fintype.piFinset (fun p : k.primeFactors => if p.1 ∣ d then Finset.range z else Finset.Ico 1 z)
    let φ : ℕ → (k.primeFactors → ℕ) := fun n p => n.factorization p.1
    have hmaps : ∀ n ∈ Fset, φ n ∈ box := by
      intro n hn
      obtain ⟨hnz, hnodd, _, hrad⟩ := Finset.mem_filter.mp hn
      have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hnodd
      have hrad' := rad_mul_eq_iff hd_odd hd_sq hnodd hk hksq hrad
      rw [Fintype.mem_piFinset]
      intro p
      have hlt : n.factorization p.1 < z := by
        have hpr := Nat.prime_of_mem_primeFactors p.2
        have hpow : p.1 ^ n.factorization p.1 ≤ n :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p.1)
        have h2pow : 2 ^ n.factorization p.1 ≤ p.1 ^ n.factorization p.1 :=
          Nat.pow_le_pow_left hpr.two_le _
        have hlt2 : n.factorization p.1 < 2 ^ n.factorization p.1 := Nat.lt_two_pow_self
        have hnz' : n < z := Finset.mem_range.mp hnz
        omega
      dsimp [φ]
      split_ifs with hpd
      · exact Finset.mem_range.mpr hlt
      · exact Finset.mem_Ico.mpr ⟨hrad'.2.2 p.1 p.2 hpd, hlt⟩
    have hinj : Set.InjOn φ Fset := by
      intro n₁ hn₁ n₂ hn₂ heq
      obtain ⟨_, hn₁odd, _, hrad₁⟩ := Finset.mem_filter.mp hn₁
      obtain ⟨_, hn₂odd, _, hrad₂⟩ := Finset.mem_filter.mp hn₂
      have hn₁0 : n₁ ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn₁odd
      have hn₂0 : n₂ ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn₂odd
      have hsub₁ := (rad_mul_eq_iff hd_odd hd_sq hn₁odd hk hksq hrad₁).2.1
      have hsub₂ := (rad_mul_eq_iff hd_odd hd_sq hn₂odd hk hksq hrad₂).2.1
      have hrec : ∀ m : ℕ, m ≠ 0 → m.primeFactors ⊆ k.primeFactors →
          m = ∏ p ∈ k.primeFactors, p ^ m.factorization p := by
        intro m hm0 hsub
        have h1 := (Nat.prod_factorization_pow_eq_self hm0).symm
        rw [Finsupp.prod, Nat.support_factorization] at h1
        conv_lhs => rw [h1]
        exact Finset.prod_subset hsub fun p _ hpnot => by
          have : m.factorization p = 0 := by
            by_contra hne
            exact hpnot (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
          rw [this, pow_zero]
      rw [hrec n₁ hn₁0 hsub₁, hrec n₂ hn₂0 hsub₂]
      refine Finset.prod_congr rfl fun p hp => ?_
      have := congr_fun heq ⟨p, hp⟩
      dsimp [φ] at this
      rw [this]
    have hval : ∀ n ∈ Fset, (1 : ℝ) / (n : ℝ) = ∏ p : k.primeFactors, ((p.1 : ℝ)⁻¹) ^ (φ n p) := by
      intro n hn
      obtain ⟨_, hnodd, _, hrad⟩ := Finset.mem_filter.mp hn
      have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hnodd
      have hsub := (rad_mul_eq_iff hd_odd hd_sq hnodd hk hksq hrad).2.1
      have hrec : n = ∏ p ∈ k.primeFactors, p ^ n.factorization p := by
        have h1 := (Nat.prod_factorization_pow_eq_self hn0).symm
        rw [Finsupp.prod, Nat.support_factorization] at h1
        conv_lhs => rw [h1]
        exact Finset.prod_subset hsub fun p _ hpnot => by
          have : n.factorization p = 0 := by
            by_contra hne
            exact hpnot (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
          rw [this, pow_zero]
      conv_lhs => rw [one_div, hrec]
      rw [Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_attach]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, inv_pow]
    have hsum_le : ∑ n ∈ Fset, (1 : ℝ) / (n : ℝ) ≤
        ∑ f ∈ box, ∏ p : k.primeFactors, ((p.1 : ℝ)⁻¹) ^ (f p) := by
      calc ∑ n ∈ Fset, (1 : ℝ) / (n : ℝ)
          = ∑ n ∈ Fset, ∏ p : k.primeFactors, ((p.1 : ℝ)⁻¹) ^ (φ n p) :=
            Finset.sum_congr rfl hval
        _ = ∑ f ∈ Fset.image φ, ∏ p : k.primeFactors, ((p.1 : ℝ)⁻¹) ^ (f p) :=
            (Finset.sum_image (f := fun f : k.primeFactors → ℕ => ∏ p : k.primeFactors, ((p.1 : ℝ)⁻¹) ^ (f p))
              (fun x hx y hy hxy => hinj hx hy hxy)).symm
        _ ≤ ∑ f ∈ box, ∏ p : k.primeFactors, ((p.1 : ℝ)⁻¹) ^ (f p) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    refine le_trans hsum_le ?_
    have hexpand : ∑ f ∈ box, ∏ p : k.primeFactors, ((p.1 : ℝ)⁻¹) ^ (f p) =
        ∏ p : k.primeFactors, ∑ a ∈ (if p.1 ∣ d then Finset.range z else Finset.Ico 1 z),
          ((p.1 : ℝ)⁻¹) ^ a := (Finset.prod_univ_sum _ _).symm
    rw [hexpand]
    rw [← Finset.prod_attach k.primeFactors (fun p => if p ∣ d then (p : ℝ) / ((p : ℝ) - 1) else 1 / ((p : ℝ) - 1))]
    refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p _ => ?_
    have hpr := Nat.prime_of_mem_primeFactors p.2
    split_ifs
    · exact geom_sum_le_inv hpr.two_le z
    · exact geom_sum_ico_le hpr.two_le z
  -- Combine with h d and factor out 1 / totient k
  have hterm : ∀ d ∈ k.divisors,
      h d * (∏ p ∈ k.primeFactors, if p ∣ d then (p : ℝ) / ((p : ℝ) - 1) else 1 / ((p : ℝ) - 1)) =
        (k.totient : ℝ)⁻¹ * w d := by
    intro d hd
    have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
    have hd_odd : Odd d := by
      by_contra hev; rw [Nat.not_odd_iff_even] at hev
      exact Nat.not_even_iff_odd.mpr hk (hev.trans_dvd hdk)
    have hd_sq : Squarefree d := hksq.squarefree_of_dvd hdk
    have hd0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd_odd
    have hdpf : d.primeFactors = k.primeFactors.filter (· ∣ d) := by
      ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter]
      constructor
      · intro ⟨hp, hpd, _⟩; exact ⟨⟨hp, hpd.trans hdk, hk0⟩, hpd⟩
      · intro ⟨⟨hp, _, _⟩, hpd⟩; exact ⟨hp, hpd, hd0⟩
    have h_eq : h d = ∏ p ∈ k.primeFactors, if p ∣ d then 1 / ((p : ℝ) * ((p : ℝ) - 2)) else 1 := by
      rw [← Finset.prod_filter, ← hdpf]
      unfold h
      have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd_sq]
      rw [w_eq_prod, hd_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p _ => by rw [div_div, mul_comm]
    have hw_eq : w d = ∏ p ∈ k.primeFactors, if p ∣ d then 1 / ((p : ℝ) - 2) else 1 := by
      rw [← Finset.prod_filter, ← hdpf, w_eq_prod]
    rw [h_eq, hw_eq, totient_of_squarefree hksq hk0, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_ge_three_of_odd hk hp
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    split_ifs <;> field_simp
  calc ∑ d ∈ k.divisors, h d *
        ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z ∧ rad (d * n) = k), (1 : ℝ) / (n : ℝ)
      ≤ ∑ d ∈ k.divisors, h d *
        ∏ p ∈ k.primeFactors, if p ∣ d then (p : ℝ) / ((p : ℝ) - 1) else 1 / ((p : ℝ) - 1) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
        have hd_odd : Odd d := by
          by_contra hev; rw [Nat.not_odd_iff_even] at hev
          exact Nat.not_even_iff_odd.mpr hk (hev.trans_dvd hdk)
        have hhd_nn : 0 ≤ h d := div_nonneg (w_pos_of_odd hd_odd).le (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left (hinner d hd) hhd_nn
    _ = ∑ d ∈ k.divisors, (k.totient : ℝ)⁻¹ * w d := Finset.sum_congr rfl hterm
    _ = (k.totient : ℝ)⁻¹ * ∑ d ∈ k.divisors, w d := (Finset.mul_sum _ _ _).symm
    _ = (k.totient : ℝ)⁻¹ * (w k * (k.totient : ℝ)) := by rw [w_mul_totient_eq_sum_w hk hksq]
    _ = w k := by
        have hkt : (k.totient : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk0)).ne'
        field_simp

private lemma odd_harmonic_lower (z d : ℕ) (hd : 1 ≤ d) (hz : d ≤ z) :
    (1 / 2 : ℝ) * (Real.log (z : ℝ) - Real.log (d : ℝ)) ≤
      ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z), (1 : ℝ) / (n : ℝ) := by
  set N := (z + d - 1) / (2 * d)
  have hmaps : ∀ j ∈ Finset.range N, 2 * j + 1 ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z) := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    have hmul : 2 * d * N ≤ z + d - 1 := Nat.mul_div_le (z + d - 1) (2 * d)
    have hdn : d * (2 * j + 1) < z := by
      have : 2 * j + 1 ≤ 2 * N - 1 := by omega
      have h1 : d * (2 * j + 1) + d ≤ 2 * d * N := by nlinarith
      omega
    have hltz : 2 * j + 1 < z := by nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltz, ⟨j, rfl⟩, hdn⟩
  have hsum_inj : ∑ j ∈ Finset.range N, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ≤
      ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z), (1 : ℝ) / (n : ℝ) := by
    let f : ℕ → ℕ := fun j => 2 * j + 1
    have hinj : Set.InjOn f (Finset.range N) := fun a _ b _ h => by dsimp [f] at h; omega
    calc ∑ j ∈ Finset.range N, (1 : ℝ) / ((f j : ℕ) : ℝ)
        = ∑ n ∈ (Finset.range N).image f, (1 : ℝ) / (n : ℝ) :=
          (Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) (fun x hx y hy hxy => hinj hx hy hxy)).symm
      _ ≤ ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ _ => by positivity)
  have htele : (1 / 2 : ℝ) * Real.log ((2 * N + 1 : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range N, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
    have hstep : ∀ j : ℕ, (1 / 2 : ℝ) * (Real.log ((2 * (j + 1) + 1 : ℕ) : ℝ) - Real.log ((2 * j + 1 : ℕ) : ℝ)) ≤
        (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
      intro j
      have hpos : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((2 * (j + 1) + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hpos2.ne' hpos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos)
      have h2 : ((2 * (j + 1) + 1 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) - 1 =
          2 / ((2 * j + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
      have h3 : (1 / 2 : ℝ) * (2 / ((2 * j + 1 : ℕ) : ℝ)) = (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by ring
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.range N) (fun j _ => hstep j)
    rw [← Finset.mul_sum] at hsum
    have htel : ∑ j ∈ Finset.range N,
        (Real.log ((2 * (j + 1) + 1 : ℕ) : ℝ) - Real.log ((2 * j + 1 : ℕ) : ℝ)) =
        Real.log ((2 * N + 1 : ℕ) : ℝ) - Real.log ((2 * 0 + 1 : ℕ) : ℝ) :=
      Finset.sum_range_sub (fun j => Real.log ((2 * j + 1 : ℕ) : ℝ)) N
    rw [htel] at hsum
    simp only [mul_zero, zero_add, Nat.cast_one, Real.log_one, sub_zero] at hsum
    exact hsum
  have hge : (z : ℝ) / (d : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
    have hgt : z + d - 1 < 2 * d * (N + 1) := by
      have hdiv := Nat.lt_div_mul_add (a := z + d - 1) (b := 2 * d) (by omega)
      have heq : (z + d - 1) / (2 * d) * (2 * d) + 2 * d = 2 * d * (N + 1) := by dsimp [N]; ring
      omega
    have hnat : z ≤ d * (2 * N + 1) := by
      have heq : 2 * d * (N + 1) = d * (2 * N + 1) + d := by ring
      omega
    have hreal : (z : ℝ) ≤ (d : ℝ) * ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [div_le_iff₀' (by positivity : (0 : ℝ) < (d : ℝ))]
  have hlog : Real.log (z : ℝ) - Real.log (d : ℝ) ≤ Real.log ((2 * N + 1 : ℕ) : ℝ) := by
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    rw [← Real.log_div hzpos.ne' hdpos.ne']
    exact Real.log_le_log (div_pos hzpos hdpos) hge
  linarith

private lemma G1_lower_of_finset {S : Finset ℕ} (hS : ∀ d ∈ S, Odd d ∧ Squarefree d) (z : ℕ) :
    ∑ d ∈ S, h d * ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z), (1 : ℝ) / (n : ℝ) ≤
      ∑ k ∈ SqfOddLt z, w k := by
  classical
  have hsplit : ∀ d ∈ S,
      ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z), (1 : ℝ) / (n : ℝ) =
        ∑ k ∈ SqfOddLt z,
          ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z ∧ rad (d * n) = k), (1 : ℝ) / (n : ℝ) := by
    intro d hd
    have hmaps : ∀ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z),
        rad (d * n) ∈ SqfOddLt z := by
      intro n hn
      obtain ⟨_, hnodd, hdn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hrodd, hrsq, _, hrle⟩ := rad_odd_sqf ((hS d hd).1.mul hnodd)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hrle hdn), hrodd, hrsq⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [Finset.mem_filter]; tauto
  calc ∑ d ∈ S, h d * ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z), (1 : ℝ) / (n : ℝ)
      = ∑ d ∈ S, ∑ k ∈ SqfOddLt z, h d *
          ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z ∧ rad (d * n) = k), (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_congr rfl fun d hd => by rw [hsplit d hd, Finset.mul_sum]
    _ = ∑ k ∈ SqfOddLt z, ∑ d ∈ S, h d *
          ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z ∧ rad (d * n) = k), (1 : ℝ) / (n : ℝ) :=
        Finset.sum_comm
    _ ≤ ∑ k ∈ SqfOddLt z, w k := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨_, hkodd, hksq⟩ := Finset.mem_filter.mp hk
        have hsub : ∑ d ∈ S, h d *
              ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z ∧ rad (d * n) = k), (1 : ℝ) / (n : ℝ) ≤
            ∑ d ∈ k.divisors, h d *
              ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z ∧ rad (d * n) = k), (1 : ℝ) / (n : ℝ) := by
          have hfilter : ∑ d ∈ S, h d *
                ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z ∧ rad (d * n) = k), (1 : ℝ) / (n : ℝ) =
              ∑ d ∈ S.filter (· ∈ k.divisors), h d *
                ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z ∧ rad (d * n) = k), (1 : ℝ) / (n : ℝ) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
            have hempty : (Finset.range z).filter (fun n => Odd n ∧ d * n < z ∧ rad (d * n) = k) = ∅ := by
              ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨_, hnodd, _, hrad⟩
              have hdk := (rad_mul_eq_iff (hS d hd).1 (hS d hd).2 hnodd hkodd hksq hrad).1
              have hk0 : k ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hkodd
              exact hnot (Finset.mem_filter.mpr ⟨hd, Nat.mem_divisors.mpr ⟨hdk, hk0⟩⟩)
            rw [hempty, Finset.sum_empty, mul_zero]
          rw [hfilter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => (Finset.mem_filter.mp hd).2) ?_
          intro d hd _
          have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
          have hd_odd : Odd d := by
            by_contra hev; rw [Nat.not_odd_iff_even] at hev
            exact Nat.not_even_iff_odd.mpr hkodd (hev.trans_dvd hdk)
          exact mul_nonneg (div_nonneg (w_pos_of_odd hd_odd).le (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ => by positivity)
        exact le_trans hsub (fiber_sum_le_w hkodd hksq)

private lemma G1_asymp_lower {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ Z0 : ℕ, 2 ≤ Z0 ∧ ∀ z : ℕ, Z0 ≤ z →
      (1 - η) ^ 2 / (2 * C2) * Real.log (z : ℝ) ≤ ∑ k ∈ SqfOddLt z, w k := by
  obtain ⟨hC2pos, htend⟩ := C2_pos_and_tendsto
  have hev := (tendsto_order.mp htend).1 ((1 - η) * C2⁻¹) (by
    have h1 : (1 - η) * C2⁻¹ < 1 * C2⁻¹ := mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hC2pos)
    rwa [one_mul] at h1)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  have hM_le := hM M le_rfl
  set PM := (Finset.range M).filter (fun p => Nat.Prime p ∧ 2 < p)
  set B := ∏ p ∈ PM, p
  have hPM_pr : ∀ p ∈ PM, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  obtain ⟨hBsq, hBne, _⟩ := prod_primes_squarefree hPM_pr
  have hBodd : Odd B := by
    have h1 : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ 2 < p) → Odd (∏ p ∈ s, p) := by
      classical
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.prod_insert hat]
        have ha := hs a (Finset.mem_insert_self a t)
        have haodd : Odd a := ha.1.odd_of_ne_two (by omega)
        exact haodd.mul (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
    exact h1 PM (fun p hp => (Finset.mem_filter.mp hp).2)
  have hS_props : ∀ d ∈ B.divisors, Odd d ∧ Squarefree d := by
    intro d hd
    have hdB : d ∣ B := Nat.dvd_of_mem_divisors hd
    have hdodd : Odd d := by
      by_contra hev; rw [Nat.not_odd_iff_even] at hev
      exact Nat.not_even_iff_odd.mpr hBodd (hev.trans_dvd hdB)
    exact ⟨hdodd, hBsq.squarefree_of_dvd hdB⟩
  have hsum_h : ∑ d ∈ B.divisors, h d =
      ∏ p ∈ PM, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    rw [sum_divisors_mul_of_prod_primes hPM_pr h h_one (fun a b ha hb hcop => h_mul_of_coprime ha hb hcop)]
    exact Finset.prod_congr rfl fun p hp => by rw [h_prime (hPM_pr p hp)]
  have hsum_h_ge : (1 - η) * C2⁻¹ ≤ ∑ d ∈ B.divisors, h d := by
    rw [hsum_h]; exact hM_le.le
  have hBpos : 1 ≤ B := Nat.pos_of_ne_zero hBne
  set Z0 := max 2 (max B (Nat.ceil (Real.exp (Real.log (B : ℝ) / η))))
  refine ⟨Z0, le_max_left _ _, fun z hz => ?_⟩
  have hBz : B ≤ z := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
  have hz2 : 2 ≤ z := le_trans (le_max_left _ _) hz
  have hlogB_le : Real.log (B : ℝ) ≤ η * Real.log (z : ℝ) := by
    have h1 : Real.exp (Real.log (B : ℝ) / η) ≤ (z : ℝ) := by
      have hceil : (Nat.ceil (Real.exp (Real.log (B : ℝ) / η)) : ℝ) ≤ (z : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz
      exact le_trans (Nat.le_ceil _) hceil
    have hzpos : (0 : ℝ) < (z : ℝ) := by positivity
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, div_le_iff₀ hη0] at h2
    linarith
  have hG1 := G1_lower_of_finset hS_props z
  refine le_trans ?_ hG1
  have hterm_ge : ∀ d ∈ B.divisors,
      h d * ((1 - η) / 2 * Real.log (z : ℝ)) ≤
        h d * ∑ n ∈ (Finset.range z).filter (fun n => Odd n ∧ d * n < z), (1 : ℝ) / (n : ℝ) := by
    intro d hd
    have hdB : d ∣ B := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdleB : d ≤ B := Nat.le_of_dvd hBpos hdB
    have hdlez : d ≤ z := le_trans hdleB hBz
    have hlogd : Real.log (d : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hdleB)
    have hhd_nn : 0 ≤ h d := div_nonneg (w_pos_of_odd (hS_props d hd).1).le (Nat.cast_nonneg _)
    have hharm := odd_harmonic_lower z d hd1 hdlez
    refine mul_le_mul_of_nonneg_left ?_ hhd_nn
    linarith
  have hsum_ge := Finset.sum_le_sum hterm_ge
  rw [← Finset.sum_mul] at hsum_ge
  refine le_trans ?_ hsum_ge
  have hlogz_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have hfac_nn : 0 ≤ (1 - η) / 2 * Real.log (z : ℝ) := mul_nonneg (by linarith) hlogz_nn
  have hmul := mul_le_mul_of_nonneg_right hsum_h_ge hfac_nn
  have heq : (1 - η) * C2⁻¹ * ((1 - η) / 2 * Real.log (z : ℝ)) =
      (1 - η) ^ 2 / (2 * C2) * Real.log (z : ℝ) := by field_simp [hC2pos.ne']
  linarith

-- === 4. Dividing out prime factors of m = e * |b| ===

private def Dset (m z : ℕ) : Finset ℕ :=
  (Finset.range z).filter (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d m)

private noncomputable def Gset (m z : ℕ) : ℝ :=
  ∑ d ∈ Dset m z, w d

private lemma G1_le_mul_Gset {m z : ℕ} (hm : m ≠ 0) :
    ∑ k ∈ SqfOddLt z, w k ≤
      (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * Gset m z := by
  classical
  set P := m.primeFactors.filter (fun p => 2 < p)
  set M := ∏ p ∈ P, p
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  obtain ⟨hMsq, hMne, hMpf⟩ := prod_primes_squarefree hP_pr
  have hsumM : ∑ a ∈ M.divisors, w a =
      ∏ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    rw [sum_divisors_mul_of_prod_primes hP_pr w w_one (fun a b ha hb hcop => w_mul_of_coprime ha hb hcop)]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp'.1
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    rw [w_prime hpr]
    have hne : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp; ring
  rw [← hsumM, Gset, Finset.sum_mul_sum]
  let f : ℕ → ℕ × ℕ := fun k => (Nat.gcd k M, k / Nat.gcd k M)
  have hmaps : ∀ k ∈ SqfOddLt z, f k ∈ M.divisors ×ˢ Dset m z := by
    intro k hk
    obtain ⟨hkz, hkodd, hksq⟩ := Finset.mem_filter.mp hk
    have hk0 : k ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hkodd
    set a := Nat.gcd k M
    set d := k / a
    have haM : a ∣ M := Nat.gcd_dvd_right k M
    have hak : a ∣ k := Nat.gcd_dvd_left k M
    have had : a * d = k := Nat.mul_div_cancel' hak
    have hdk : d ∣ k := ⟨a, by rw [mul_comm, had]⟩
    have hdodd : Odd d := by
      by_contra hev; rw [Nat.not_odd_iff_even] at hev
      exact Nat.not_even_iff_odd.mpr hkodd (hev.trans_dvd hdk)
    have hdsq : Squarefree d := hksq.squarefree_of_dvd hdk
    have hdz : d < z := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdk) (Finset.mem_range.mp hkz)
    have hdcop : Nat.Coprime d m := by
      refine Nat.coprime_of_dvd' fun p hp hpd hpm => ?_
      have hd0 : d ≠ 0 := fun h => Nat.not_odd_zero (h ▸ hdodd)
      have hp3 : 3 ≤ p := prime_ge_three_of_odd hdodd (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩)
      have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩, by omega⟩
      have hpM : p ∣ M := Finset.dvd_prod_of_mem _ hpP
      have hpk : p ∣ k := hpd.trans hdk
      have hpa : p ∣ a := Nat.dvd_gcd hpk hpM
      have hp2k : p * p ∣ k := by rw [← had]; exact mul_dvd_mul hpa hpd
      exact False.elim (hp.not_isUnit (hksq p hp2k))
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨haM, hMne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdz, hdodd, hdsq, hdcop⟩⟩
  have hinj : Set.InjOn f (SqfOddLt z) := by
    intro k₁ _ k₂ _ heq
    have h1 : (f k₁).1 * (f k₁).2 = k₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left k₁ M)
    have h2 : (f k₂).1 * (f k₂).2 = k₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left k₂ M)
    rw [← h1, ← h2, heq]
  have hval : ∀ k ∈ SqfOddLt z, w k = w (f k).1 * w (f k).2 := by
    intro k hk
    obtain ⟨_, hkodd, hksq⟩ := Finset.mem_filter.mp hk
    have hk0 : k ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hkodd
    set a := Nat.gcd k M
    set d := k / a
    have hak : a ∣ k := Nat.gcd_dvd_left k M
    have had : a * d = k := Nat.mul_div_cancel' hak
    have ha0 : a ≠ 0 := fun h => hk0 (by rw [← had, h, zero_mul])
    have hd0 : d ≠ 0 := fun h => hk0 (by rw [← had, h, mul_zero])
    have hcop : Nat.Coprime a d := by
      refine Nat.coprime_of_dvd' fun p hp hpa hpd => ?_
      have hp2k : p * p ∣ k := by rw [← had]; exact mul_dvd_mul hpa hpd
      exact False.elim (hp.not_isUnit (hksq p hp2k))
    dsimp [f]
    rw [← w_mul_of_coprime ha0 hd0 hcop, had]
  calc ∑ k ∈ SqfOddLt z, w k
      = ∑ k ∈ SqfOddLt z, w (f k).1 * w (f k).2 := Finset.sum_congr rfl hval
    _ = ∑ x ∈ (SqfOddLt z).image f, w x.1 * w x.2 :=
        (Finset.sum_image (f := fun x : ℕ × ℕ => w x.1 * w x.2) (fun x hx y hy hxy => hinj hx hy hxy)).symm
    _ ≤ ∑ x ∈ M.divisors ×ˢ Dset m z, w x.1 * w x.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) ?_
        intro x hx _
        have hx1 := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).1
        have hx2 := (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2.1
        have hM_odd : Odd M := by
          have h1 : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ 2 < p) → Odd (∏ p ∈ s, p) := by
            intro s hs
            induction s using Finset.induction_on with
            | empty => simp
            | insert a t hat ih =>
              rw [Finset.prod_insert hat]
              have ha := hs a (Finset.mem_insert_self a t)
              exact (ha.1.odd_of_ne_two (by omega)).mul (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
          exact h1 P (fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
            (Finset.mem_filter.mp hp).2⟩)
        have haodd : Odd x.1 := by
          by_contra hev; rw [Nat.not_odd_iff_even] at hev
          exact Nat.not_even_iff_odd.mpr hM_odd (hev.trans_dvd hx1)
        exact mul_nonneg (w_pos_of_odd haodd).le (w_pos_of_odd hx2).le
    _ = ∑ a ∈ M.divisors, ∑ d ∈ Dset m z, w a * w d := Finset.sum_product _ _ _

-- === 5. Optimal 1D Selberg weights λ_d ===

private lemma sum_divisors_moebius_real (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have hz := congr_arg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hz
  have h1 : ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun d e => ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hne : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd)).ne'
    simp [ArithmeticFunction.zeta_apply, hne]
  rw [h1] at hz
  have hzR : ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) =
      ((if n = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast hz
  push_cast at hzR
  split_ifs at hzR ⊢ <;> simpa using hzR

private lemma Dset_dvd_mem {m z d a : ℕ} (hd : d ∈ Dset m z) (ha : a ∣ d) : a ∈ Dset m z := by
  obtain ⟨hdz, hdodd, hdsq, hdcop⟩ := Finset.mem_filter.mp hd
  have hd0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hdodd
  have haodd : Odd a := by
    by_contra hev; rw [Nat.not_odd_iff_even] at hev
    exact Nat.not_even_iff_odd.mpr hdodd (hev.trans_dvd ha)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) ha)
    (Finset.mem_range.mp hdz)), haodd, hdsq.squarefree_of_dvd ha, hdcop.coprime_dvd_left ha⟩

private lemma one_mem_Dset {m z : ℕ} (hz : 2 ≤ z) : 1 ∈ Dset m z :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), odd_one, squarefree_one, Nat.coprime_one_left m⟩

private lemma Gset_pos {m z : ℕ} (hz : 2 ≤ z) : 0 < Gset m z := by
  unfold Gset
  have h1 : w 1 ≤ ∑ d ∈ Dset m z, w d :=
    Finset.single_le_sum (fun d hd => (w_pos_of_odd (Finset.mem_filter.mp hd).2.1).le) (one_mem_Dset hz)
  rw [w_one] at h1; linarith

private lemma totient_lcm_mul_gcd {d₁ d₂ : ℕ} (hsq₁ : Squarefree d₁) (hd₁ : d₁ ≠ 0)
    (hsq₂ : Squarefree d₂) (hd₂ : d₂ ≠ 0) :
    ((Nat.lcm d₁ d₂).totient : ℝ) * ((Nat.gcd d₁ d₂).totient : ℝ) =
      (d₁.totient : ℝ) * (d₂.totient : ℝ) := by
  have hlcm0 : Nat.lcm d₁ d₂ ≠ 0 := Nat.lcm_ne_zero hd₁ hd₂
  have hgcd0 : Nat.gcd d₁ d₂ ≠ 0 := (Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_ne_zero hd₁)).ne'
  have hsq_gcd : Squarefree (Nat.gcd d₁ d₂) := hsq₁.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
  have hsq_lcm : Squarefree (Nat.lcm d₁ d₂) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hp2
    rcases (Nat.Prime.dvd_lcm hp).mp (dvd_trans (dvd_mul_left p p) hp2) with h1 | h2
    · have hp1 : ¬(p * p ∣ d₁) := fun h => hp.not_isUnit (hsq₁ p h)
      have hp2' : ¬(p * p ∣ d₂) := fun h => hp.not_isUnit (hsq₂ p h)
      have hfac := Nat.factorization_lcm hd₁ hd₂
      have hv : 2 ≤ (Nat.lcm d₁ d₂).factorization p := by
        have h := (hp.pow_dvd_iff_le_factorization hlcm0).mp (by rwa [sq] : p ^ 2 ∣ Nat.lcm d₁ d₂)
        exact h
      rw [hfac, Finsupp.sup_apply] at hv
      have h1v : d₁.factorization p ≤ 1 := by
        by_contra hlt; push Not at hlt
        exact hp1 (by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization hd₁).mpr hlt)
      have h2v : d₂.factorization p ≤ 1 := by
        by_contra hlt; push Not at hlt
        exact hp2' (by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization hd₂).mpr hlt)
      omega
    · have hp1 : ¬(p * p ∣ d₁) := fun h => hp.not_isUnit (hsq₁ p h)
      have hp2' : ¬(p * p ∣ d₂) := fun h => hp.not_isUnit (hsq₂ p h)
      have hfac := Nat.factorization_lcm hd₁ hd₂
      have hv : 2 ≤ (Nat.lcm d₁ d₂).factorization p :=
        (hp.pow_dvd_iff_le_factorization hlcm0).mp (by rwa [sq] : p ^ 2 ∣ Nat.lcm d₁ d₂)
      rw [hfac, Finsupp.sup_apply] at hv
      have h1v : d₁.factorization p ≤ 1 := by
        by_contra hlt; push Not at hlt
        exact hp1 (by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization hd₁).mpr hlt)
      have h2v : d₂.factorization p ≤ 1 := by
        by_contra hlt; push Not at hlt
        exact hp2' (by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization hd₂).mpr hlt)
      omega
  rw [totient_of_squarefree hsq_lcm hlcm0, totient_of_squarefree hsq_gcd hgcd0,
    totient_of_squarefree hsq₁ hd₁, totient_of_squarefree hsq₂ hd₂]
  have hu : (Nat.lcm d₁ d₂).primeFactors = d₁.primeFactors ∪ d₂.primeFactors := by
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_union]
    constructor
    · intro ⟨hp, hpl, _⟩
      rcases (hp.dvd_lcm).mp hpl with h1 | h2
      · exact Or.inl ⟨hp, h1, hd₁⟩
      · exact Or.inr ⟨hp, h2, hd₂⟩
    · rintro (⟨hp, h1, _⟩ | ⟨hp, h2, _⟩)
      · exact ⟨hp, h1.trans (Nat.dvd_lcm_left d₁ d₂), hlcm0⟩
      · exact ⟨hp, h2.trans (Nat.dvd_lcm_right d₁ d₂), hlcm0⟩
  have hi : (Nat.gcd d₁ d₂).primeFactors = d₁.primeFactors ∩ d₂.primeFactors := by
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_inter]
    constructor
    · intro ⟨hp, hpg, _⟩
      exact ⟨⟨hp, hpg.trans (Nat.gcd_dvd_left d₁ d₂), hd₁⟩, ⟨hp, hpg.trans (Nat.gcd_dvd_right d₁ d₂), hd₂⟩⟩
    · intro ⟨⟨hp, h1, _⟩, ⟨_, h2, _⟩⟩
      exact ⟨hp, Nat.dvd_gcd h1 h2, hgcd0⟩
  rw [hu, hi]
  exact Finset.prod_union_inter

private noncomputable def selbergY (m z r : ℕ) : ℝ :=
  if r ∈ Dset m z then (ArithmeticFunction.moebius r : ℝ) * w r / Gset m z else 0

private noncomputable def selbergLam (m z d : ℕ) : ℝ :=
  if d ∈ Dset m z then
    (d.totient : ℝ) * ∑ r ∈ (Dset m z).filter (fun r => d ∣ r),
      (ArithmeticFunction.moebius (r / d) : ℝ) * selbergY m z r
  else 0

private lemma selberg_inner_sum {m z r : ℕ} (hr : r ∈ Dset m z) :
    ∑ d ∈ (Dset m z).filter (fun d => r ∣ d), selbergLam m z d / (d.totient : ℝ) =
      selbergY m z r := by
  classical
  have h1 : ∀ d ∈ (Dset m z).filter (fun d => r ∣ d),
      selbergLam m z d / (d.totient : ℝ) =
        ∑ s ∈ (Dset m z).filter (fun s => d ∣ s),
          (ArithmeticFunction.moebius (s / d) : ℝ) * selbergY m z s := by
    intro d hd
    have hdD : d ∈ Dset m z := (Finset.mem_filter.mp hd).1
    have hd0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero (Finset.mem_filter.mp hdD).2.1
    have hdt : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0)).ne'
    unfold selbergLam
    simp only [hdD, ↓reduceIte]
    exact mul_div_cancel_left₀ _ hdt
  rw [Finset.sum_congr rfl h1]
  -- Swap sum over d (r | d) and s (d | s)
  have hswap : ∑ d ∈ (Dset m z).filter (fun d => r ∣ d),
        ∑ s ∈ (Dset m z).filter (fun s => d ∣ s),
          (ArithmeticFunction.moebius (s / d) : ℝ) * selbergY m z s =
      ∑ s ∈ (Dset m z).filter (fun s => r ∣ s),
        (∑ d ∈ (Dset m z).filter (fun d => r ∣ d ∧ d ∣ s), (ArithmeticFunction.moebius (s / d) : ℝ)) *
          selbergY m z s := by
    have hL : ∑ d ∈ (Dset m z).filter (fun d => r ∣ d),
          ∑ s ∈ (Dset m z).filter (fun s => d ∣ s),
            (ArithmeticFunction.moebius (s / d) : ℝ) * selbergY m z s =
        ∑ d ∈ Dset m z, ∑ s ∈ Dset m z,
          if r ∣ d ∧ d ∣ s then (ArithmeticFunction.moebius (s / d) : ℝ) * selbergY m z s else 0 := by
      simp_rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hrd : r ∣ d
      · simp only [hrd, true_and, ↓reduceIte]
      · simp only [hrd, false_and, ↓reduceIte, Finset.sum_const_zero]
    have hR : ∑ s ∈ (Dset m z).filter (fun s => r ∣ s),
          (∑ d ∈ (Dset m z).filter (fun d => r ∣ d ∧ d ∣ s), (ArithmeticFunction.moebius (s / d) : ℝ)) *
            selbergY m z s =
        ∑ s ∈ Dset m z, ∑ d ∈ Dset m z,
          if r ∣ d ∧ d ∣ s then (ArithmeticFunction.moebius (s / d) : ℝ) * selbergY m z s else 0 := by
      simp_rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hrs : r ∣ s
      · simp only [hrs, ↓reduceIte]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> ring
      · simp only [hrs, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun d _ => ?_
        split_ifs with h1'
        · exact absurd (h1'.1.trans h1'.2) hrs
        · rfl
    rw [hL, hR, Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ s ∈ (Dset m z).filter (fun s => r ∣ s),
      (∑ d ∈ (Dset m z).filter (fun d => r ∣ d ∧ d ∣ s), (ArithmeticFunction.moebius (s / d) : ℝ)) =
        if s = r then 1 else 0 := by
    intro s hs
    obtain ⟨hsD, hrs⟩ := Finset.mem_filter.mp hs
    have hr0 : r ≠ 0 := by rintro rfl; exact Nat.not_odd_zero (Finset.mem_filter.mp hr).2.1
    have hs0 : s ≠ 0 := by rintro rfl; exact Nat.not_odd_zero (Finset.mem_filter.mp hsD).2.1
    set q := s / r
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hrs) (Nat.pos_of_ne_zero hr0)
    have hbij : ∑ d ∈ (Dset m z).filter (fun d => r ∣ d ∧ d ∣ s), (ArithmeticFunction.moebius (s / d) : ℝ) =
        ∑ t ∈ q.divisors, (ArithmeticFunction.moebius t : ℝ) := by
      refine Finset.sum_bij (fun d _ => s / d) ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨_, hrd, hds⟩ := Finset.mem_filter.mp hd
        refine Nat.mem_divisors.mpr ⟨?_, hq_pos.ne'⟩
        rcases hrd with ⟨u, rfl⟩
        have hsd : r * u * (s / (r * u)) = s := Nat.mul_div_cancel' hds
        have hsr : r * q = s := Nat.mul_div_cancel' hrs
        refine ⟨u, ?_⟩
        have : r * q = r * (u * (s / (r * u))) := by rw [← mul_assoc, hsd, hsr]
        exact mul_comm u (s / (r * u)) ▸ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr0) this
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1 : d₁ * (s / d₁) = s := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2.2
        have h2 : d₂ * (s / d₂) = s := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2.2
        have hsd_pos : 0 < s / d₁ := Nat.div_pos
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) (Finset.mem_filter.mp hd₁).2.2)
          (Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).2.1))
        exact Nat.eq_of_mul_eq_mul_right hsd_pos (by rw [h1, heq, h2])
      · intro t ht
        have htq : t ∣ q := Nat.dvd_of_mem_divisors ht
        set d := r * (q / t)
        have hsd : d * t = s := by
          calc r * (q / t) * t = r * ((q / t) * t) := by ring
            _ = r * q := by rw [Nat.div_mul_cancel htq]
            _ = s := Nat.mul_div_cancel' hrs
        have hds : d ∣ s := ⟨t, hsd.symm⟩
        have hdD : d ∈ Dset m z := Dset_dvd_mem hsD hds
        refine ⟨d, Finset.mem_filter.mpr ⟨hdD, dvd_mul_right r _, hds⟩, ?_⟩
        have hd0 : d ≠ 0 := fun h => hs0 (by rw [← hsd, h, zero_mul])
        exact Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hd0) hsd.symm
      · intro _ _; rfl
    rw [hbij, sum_divisors_moebius_real q hq_pos]
    have hq1 : q = 1 ↔ s = r := by
      constructor
      · intro hq; have := Nat.mul_div_cancel' hrs; rw [show s / r = q from rfl, hq, mul_one] at this; exact this.symm
      · intro hsr; subst hsr; exact Nat.div_self (Nat.pos_of_ne_zero hr0)
    simp [hq1]
  rw [Finset.sum_congr rfl fun s hs => by rw [hinner s hs]]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_filter, hr, dvd_refl, and_self, ↓reduceIte]

private lemma selberg_quad_eq {m z : ℕ} (hz : 2 ≤ z) :
    ∑ d₁ ∈ Dset m z, ∑ d₂ ∈ Dset m z,
        selbergLam m z d₁ * selbergLam m z d₂ / ((Nat.lcm d₁ d₂).totient : ℝ) =
      1 / Gset m z := by
  classical
  have hterm : ∀ d₁ ∈ Dset m z, ∀ d₂ ∈ Dset m z,
      selbergLam m z d₁ * selbergLam m z d₂ / ((Nat.lcm d₁ d₂).totient : ℝ) =
        ∑ r ∈ Dset m z,
          if r ∣ d₁ ∧ r ∣ d₂ then
            (w r)⁻¹ * (selbergLam m z d₁ / (d₁.totient : ℝ)) * (selbergLam m z d₂ / (d₂.totient : ℝ))
          else 0 := by
    intro d₁ hd₁ d₂ hd₂
    obtain ⟨_, hodd₁, hsq₁, _⟩ := Finset.mem_filter.mp hd₁
    obtain ⟨_, hodd₂, hsq₂, _⟩ := Finset.mem_filter.mp hd₂
    have hd₁0 : d₁ ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hodd₁
    have hd₂0 : d₂ ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hodd₂
    have hgcd_odd : Odd (Nat.gcd d₁ d₂) := by
      by_contra hev; rw [Nat.not_odd_iff_even] at hev
      exact Nat.not_even_iff_odd.mpr hodd₁ (hev.trans_dvd (Nat.gcd_dvd_left d₁ d₂))
    have hgcd_sq : Squarefree (Nat.gcd d₁ d₂) := hsq₁.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
    have hlcm_pos : 0 < (Nat.lcm d₁ d₂).totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁0 hd₂0))
    have ht1_pos : 0 < d₁.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd₁0)
    have ht2_pos : 0 < d₂.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd₂0)
    have htot := totient_lcm_mul_gcd hsq₁ hd₁0 hsq₂ hd₂0
    have hinv_lcm : (1 : ℝ) / ((Nat.lcm d₁ d₂).totient : ℝ) =
        ((Nat.gcd d₁ d₂).totient : ℝ) / ((d₁.totient : ℝ) * (d₂.totient : ℝ)) := by
      have h1 : ((Nat.lcm d₁ d₂).totient : ℝ) ≠ 0 := by exact_mod_cast hlcm_pos.ne'
      have h2 : (d₁.totient : ℝ) ≠ 0 := by exact_mod_cast ht1_pos.ne'
      have h3 : (d₂.totient : ℝ) ≠ 0 := by exact_mod_cast ht2_pos.ne'
      rw [div_eq_div_iff h1 (mul_ne_zero h2 h3), one_mul, mul_comm ((Nat.gcd d₁ d₂).totient : ℝ), htot]
    have hgcd_divs : (Nat.gcd d₁ d₂).divisors = (Dset m z).filter (fun r => r ∣ d₁ ∧ r ∣ d₂) := by
      ext r; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · intro ⟨⟨h1, h2⟩, _⟩; exact ⟨Dset_dvd_mem hd₁ h1, h1, h2⟩
      · intro ⟨_, h1, h2⟩
        exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_ne_zero hd₁0)).ne'⟩
    rw [show selbergLam m z d₁ * selbergLam m z d₂ / ((Nat.lcm d₁ d₂).totient : ℝ) =
        (1 / ((Nat.lcm d₁ d₂).totient : ℝ)) * (selbergLam m z d₁ * selbergLam m z d₂) by ring,
      hinv_lcm, totient_eq_sum_w_inv hgcd_odd hgcd_sq, hgcd_divs, ← Finset.sum_filter]
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  calc ∑ d₁ ∈ Dset m z, ∑ d₂ ∈ Dset m z,
          selbergLam m z d₁ * selbergLam m z d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)
      = ∑ d₁ ∈ Dset m z, ∑ d₂ ∈ Dset m z, ∑ r ∈ Dset m z,
          if r ∣ d₁ ∧ r ∣ d₂ then
            (w r)⁻¹ * (selbergLam m z d₁ / (d₁.totient : ℝ)) * (selbergLam m z d₂ / (d₂.totient : ℝ))
          else 0 := Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
    _ = ∑ r ∈ Dset m z, (w r)⁻¹ *
          (∑ d ∈ (Dset m z).filter (fun d => r ∣ d), selbergLam m z d / (d.totient : ℝ)) ^ 2 := by
        have h3swap : ∑ d₁ ∈ Dset m z, ∑ d₂ ∈ Dset m z, ∑ r ∈ Dset m z,
            (if r ∣ d₁ ∧ r ∣ d₂ then
              (w r)⁻¹ * (selbergLam m z d₁ / (d₁.totient : ℝ)) * (selbergLam m z d₂ / (d₂.totient : ℝ))
            else 0) =
          ∑ r ∈ Dset m z, ∑ d₁ ∈ Dset m z, ∑ d₂ ∈ Dset m z,
            if r ∣ d₁ ∧ r ∣ d₂ then
              (w r)⁻¹ * (selbergLam m z d₁ / (d₁.totient : ℝ)) * (selbergLam m z d₂ / (d₂.totient : ℝ))
            else 0 := by
          conv_lhs => arg 2; ext d₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [h3swap]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        by_cases h1 : r ∣ d₁
        · simp only [h1, true_and, ↓reduceIte]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          split_ifs <;> ring
        · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
    _ = ∑ r ∈ Dset m z, (w r)⁻¹ * (selbergY m z r) ^ 2 :=
        Finset.sum_congr rfl fun r hr => by rw [selberg_inner_sum hr]
    _ = ∑ r ∈ Dset m z, w r / (Gset m z) ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrodd := (Finset.mem_filter.mp hr).2.1
        have hrsq := (Finset.mem_filter.mp hr).2.2.1
        have hwr_ne : w r ≠ 0 := (w_pos_of_odd hrodd).ne'
        have hmu_sq : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hrsq]
          push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        unfold selbergY
        simp only [hr, ↓reduceIte]
        field_simp [hwr_ne]
        rw [hmu_sq]
    _ = (∑ r ∈ Dset m z, w r) / (Gset m z) ^ 2 := (Finset.sum_div _ _ _).symm
    _ = 1 / Gset m z := by
        have hGne : Gset m z ≠ 0 := (Gset_pos hz).ne'
        change Gset m z / (Gset m z) ^ 2 = 1 / Gset m z
        field_simp

private lemma selbergLam_one {m z : ℕ} (hz : 2 ≤ z) : selbergLam m z 1 = 1 := by
  have h1 : 1 ∈ Dset m z := one_mem_Dset hz
  unfold selbergLam
  simp only [h1, ↓reduceIte, Nat.totient_one, Nat.cast_one, one_mul]
  have hfilt : (Dset m z).filter (fun r => 1 ∣ r) = Dset m z := by
    ext r; simp
  rw [hfilt]
  have hterm : ∀ r ∈ Dset m z,
      (ArithmeticFunction.moebius (r / 1) : ℝ) * selbergY m z r = w r / Gset m z := by
    intro r hr
    have hrsq := (Finset.mem_filter.mp hr).2.2.1
    have hmu_sq : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hrsq]
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    unfold selbergY
    simp only [Nat.div_one, hr, ↓reduceIte]
    calc (ArithmeticFunction.moebius r : ℝ) * ((ArithmeticFunction.moebius r : ℝ) * w r / Gset m z)
        = (ArithmeticFunction.moebius r : ℝ) ^ 2 * w r / Gset m z := by ring
      _ = w r / Gset m z := by rw [hmu_sq, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  exact div_self (Gset_pos hz).ne'

private lemma selbergLam_abs_le_one {m z d : ℕ} (hz : 2 ≤ z) (hd : d ∈ Dset m z) :
    |selbergLam m z d| ≤ 1 := by
  classical
  obtain ⟨_, hdodd, hdsq, _⟩ := Finset.mem_filter.mp hd
  have hd0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hdodd
  have hGpos : 0 < Gset m z := Gset_pos hz
  set K := (Dset m z).filter (fun k => d * k < z ∧ Nat.Coprime k d)
  have hsum_eq : ∑ r ∈ (Dset m z).filter (fun r => d ∣ r),
        (ArithmeticFunction.moebius (r / d) : ℝ) * selbergY m z r =
      (ArithmeticFunction.moebius d : ℝ) * (w d / Gset m z) * ∑ k ∈ K, w k := by
    have hbij : ∑ r ∈ (Dset m z).filter (fun r => d ∣ r),
          (ArithmeticFunction.moebius (r / d) : ℝ) * selbergY m z r =
        ∑ k ∈ K, (ArithmeticFunction.moebius k : ℝ) * selbergY m z (d * k) := by
      refine Finset.sum_bij (fun r _ => r / d) ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hrD, hdr⟩ := Finset.mem_filter.mp hr
        obtain ⟨hrz, hrodd, hrsq, hrcop⟩ := Finset.mem_filter.mp hrD
        have hdr_eq : d * (r / d) = r := Nat.mul_div_cancel' hdr
        have hk_dvd : r / d ∣ r := ⟨d, by rw [mul_comm, hdr_eq]⟩
        have hkD : r / d ∈ Dset m z := Dset_dvd_mem hrD hk_dvd
        have hkcop : Nat.Coprime (r / d) d := by
          refine Nat.coprime_of_dvd' fun p hp hpk hpd => ?_
          have hp2 : p * p ∣ r := by rw [← hdr_eq]; exact mul_dvd_mul hpd hpk
          exact False.elim (hp.not_isUnit (hrsq p hp2))
        exact Finset.mem_filter.mpr ⟨hkD, by rw [hdr_eq]; exact Finset.mem_range.mp hrz, hkcop⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2
        rw [← h1, ← h2, heq]
      · intro k hk
        obtain ⟨hkD, hdkz, hkcop⟩ := Finset.mem_filter.mp hk
        obtain ⟨_, hkodd, hksq, hkcopm⟩ := Finset.mem_filter.mp hkD
        have hdcopm := (Finset.mem_filter.mp hd).2.2.2
        have hdkD : d * k ∈ Dset m z := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hdkz, hdodd.mul hkodd,
            (Nat.squarefree_mul hkcop.symm).mpr ⟨hdsq, hksq⟩, hdcopm.mul_left hkcopm⟩
        refine ⟨d * k, Finset.mem_filter.mpr ⟨hdkD, dvd_mul_right d k⟩,
          Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd0)⟩
      · intro r hr
        rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hr).2]
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hkD, hdkz, hkcop⟩ := Finset.mem_filter.mp hk
    obtain ⟨_, hkodd, hksq, hkcopm⟩ := Finset.mem_filter.mp hkD
    have hk0 : k ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hkodd
    have hdcopm := (Finset.mem_filter.mp hd).2.2.2
    have hdkD : d * k ∈ Dset m z := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hdkz, hdodd.mul hkodd,
        (Nat.squarefree_mul hkcop.symm).mpr ⟨hdsq, hksq⟩, hdcopm.mul_left hkcopm⟩
    have hmu_mul : ArithmeticFunction.moebius (d * k) =
        ArithmeticFunction.moebius d * ArithmeticFunction.moebius k :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hkcop.symm
    have hmu_sq : (ArithmeticFunction.moebius k : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hksq]
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    unfold selbergY
    simp only [hdkD, ↓reduceIte]
    rw [hmu_mul, Int.cast_mul, w_mul_of_coprime hd0 hk0 hkcop.symm]
    calc (ArithmeticFunction.moebius k : ℝ) *
          ((ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius k : ℝ) * (w d * w k) / Gset m z)
        = (ArithmeticFunction.moebius k : ℝ) ^ 2 * ((ArithmeticFunction.moebius d : ℝ) * (w d / Gset m z) * w k) := by ring
      _ = (ArithmeticFunction.moebius d : ℝ) * (w d / Gset m z) * w k := by rw [hmu_sq, one_mul]
  unfold selbergLam
  simp only [hd, ↓reduceIte]
  rw [hsum_eq]
  have habs_mu : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hdsq]
    push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  have hsumK_nn : 0 ≤ ∑ k ∈ K, w k :=
    Finset.sum_nonneg fun k hk => (w_pos_of_odd (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.1).le
  have hprod_eq : |(d.totient : ℝ) * ((ArithmeticFunction.moebius d : ℝ) * (w d / Gset m z) * ∑ k ∈ K, w k)| =
      (w d * (d.totient : ℝ)) * (∑ k ∈ K, w k) / Gset m z := by
    rw [abs_mul, abs_mul, abs_mul, habs_mu, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (div_nonneg (w_pos_of_odd hdodd).le hGpos.le), abs_of_nonneg hsumK_nn]
    ring
  rw [hprod_eq, w_mul_totient_eq_sum_w hdodd hdsq, div_le_one hGpos, Finset.sum_mul_sum]
  rw [← Finset.sum_product']
  let φ : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  have hmaps : ∀ x ∈ d.divisors ×ˢ K, φ x ∈ Dset m z := by
    intro x hx
    have hxa : x.1 ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).1
    obtain ⟨hkD, hdkz, hkcop⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hx).2
    have haD := Dset_dvd_mem hd hxa
    have hcop_ak : Nat.Coprime x.1 x.2 := (hkcop.coprime_dvd_right hxa).symm
    have hale : x.1 ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hxa
    have hltz : x.1 * x.2 < z := lt_of_le_of_lt (Nat.mul_le_mul_right x.2 hale) hdkz
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltz,
      (Finset.mem_filter.mp haD).2.1.mul (Finset.mem_filter.mp hkD).2.1,
      (Nat.squarefree_mul hcop_ak).mpr ⟨(Finset.mem_filter.mp haD).2.2.1, (Finset.mem_filter.mp hkD).2.2.1⟩,
      (Finset.mem_filter.mp haD).2.2.2.mul_left (Finset.mem_filter.mp hkD).2.2.2⟩
  have hinj : Set.InjOn φ (↑(d.divisors ×ˢ K) : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have hx' : x ∈ d.divisors ×ˢ K := Finset.mem_coe.mp hx
    have hy' : y ∈ d.divisors ×ˢ K := Finset.mem_coe.mp hy
    have hxa : x.1 ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx').1
    have hya : y.1 ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hy').1
    have hxkc : Nat.Coprime x.2 d := (Finset.mem_filter.mp (Finset.mem_product.mp hx').2).2.2
    have hykc : Nat.Coprime y.2 d := (Finset.mem_filter.mp (Finset.mem_product.mp hy').2).2.2
    have hgx : Nat.gcd (x.1 * x.2) d = x.1 := by
      have h1 := Nat.Coprime.gcd_mul_right_cancel x.1 hxkc
      rwa [Nat.gcd_eq_left hxa] at h1
    have hgy : Nat.gcd (y.1 * y.2) d = y.1 := by
      have h1 := Nat.Coprime.gcd_mul_right_cancel y.1 hykc
      rwa [Nat.gcd_eq_left hya] at h1
    have h1 : x.1 = y.1 := by rw [← hgx, ← hgy]; exact congr_arg (fun n => Nat.gcd n d) hxy
    have hx1_pos : 0 < x.1 := Nat.pos_of_mem_divisors (Finset.mem_product.mp hx').1
    dsimp [φ] at hxy
    have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (h1 ▸ hxy)
    exact Prod.ext h1 h2
  have hval : ∀ x ∈ d.divisors ×ˢ K, w x.1 * w x.2 = w (φ x) := by
    intro x hx
    have hxa : x.1 ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).1
    have hx1_ne : x.1 ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_product.mp hx).1).ne'
    obtain ⟨hkD, _, hkcop⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hx).2
    have hx2_ne : x.2 ≠ 0 := fun h => Nat.not_odd_zero (h ▸ (Finset.mem_filter.mp hkD).2.1)
    exact (w_mul_of_coprime hx1_ne hx2_ne (hkcop.coprime_dvd_right hxa).symm).symm
  calc ∑ x ∈ d.divisors ×ˢ K, w x.1 * w x.2
      = ∑ x ∈ d.divisors ×ˢ K, w (φ x) := Finset.sum_congr rfl hval
    _ = ∑ n ∈ (d.divisors ×ˢ K).image φ, w n :=
        (Finset.sum_image (f := w) (fun x hx y hy hxy => hinj hx hy hxy)).symm
    _ ≤ ∑ n ∈ Dset m z, w n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun n hn _ => (w_pos_of_odd (Finset.mem_filter.mp hn).2.1).le)

-- === 6. Linear congruence mod d coprime to e * |b| ===

private lemma linear_congr_residue {e d : ℕ} {b σ : ℤ}
    (hd : 0 < d) (hσ : σ = 1 ∨ σ = -1) (hcop_e : Nat.Coprime d e)
    (hcop_b : Nat.Coprime d (Int.natAbs b)) :
    ∃ a : ℕ, Nat.Coprime a d ∧ ∀ k : ℕ, ((d : ℤ) ∣ b + σ * (e : ℤ) * (k : ℤ)) ↔ k % d = a % d := by
  have : NeZero d := ⟨hd.ne'⟩
  have hu_e : IsUnit ((e : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime e d).mpr hcop_e.symm
  have hu_σ : IsUnit ((σ : ℤ) : ZMod d) := by
    rcases hσ with rfl | rfl
    · simp
    · simp [isUnit_one.neg]
  have hu_b : IsUnit ((b : ℤ) : ZMod d) := by
    have habs : IsUnit ((Int.natAbs b : ℕ) : ZMod d) :=
      (ZMod.isUnit_iff_coprime (Int.natAbs b) d).mpr hcop_b.symm
    rcases Int.natAbs_eq b with hb | hb
    · rw [hb]; simpa using habs
    · rw [hb]; simpa using habs.neg
  have hu_se : IsUnit (((σ : ℤ) : ZMod d) * ((e : ℕ) : ZMod d)) := hu_σ.mul hu_e
  let u_inv : ZMod d := ↑(hu_se.unit⁻¹)
  let u : ZMod d := -((b : ℤ) : ZMod d) * u_inv
  have hu : IsUnit u := (hu_b.neg).mul hu_se.unit⁻¹.isUnit
  let a : ℕ := u.val
  have ha_cast : ((a : ℕ) : ZMod d) = u := ZMod.natCast_zmod_val u
  have ha_cop : Nat.Coprime a d := (ZMod.isUnit_iff_coprime a d).mp (by rwa [ha_cast])
  refine ⟨a, ha_cop, fun k => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.natCast_eq_natCast_iff', ha_cast]
  push_cast
  have hmul_inv : (((σ : ℤ) : ZMod d) * ((e : ℕ) : ZMod d)) * u_inv = 1 :=
    hu_se.unit.mul_inv
  have hinv_mul : u_inv * (((σ : ℤ) : ZMod d) * ((e : ℕ) : ZMod d)) = 1 :=
    hu_se.unit.inv_mul
  constructor
  · intro h0
    have h1 : (((σ : ℤ) : ZMod d) * ((e : ℕ) : ZMod d)) * (k : ZMod d) = -((b : ℤ) : ZMod d) := by
      have : ((b : ℤ) : ZMod d) + ((σ : ℤ) : ZMod d) * ((e : ℕ) : ZMod d) * (k : ZMod d) = 0 := h0
      linear_combination this
    calc (k : ZMod d) = 1 * (k : ZMod d) := (one_mul _).symm
      _ = (u_inv * (((σ : ℤ) : ZMod d) * ((e : ℕ) : ZMod d))) * (k : ZMod d) := by
          rw [hinv_mul]
      _ = u_inv * ((((σ : ℤ) : ZMod d) * ((e : ℕ) : ZMod d)) * (k : ZMod d)) := by ring
      _ = u_inv * (-((b : ℤ) : ZMod d)) := by rw [h1]
      _ = u := by dsimp [u]; ring
  · intro hk
    rw [hk]
    dsimp [u]
    calc ((b : ℤ) : ZMod d) + ((σ : ℤ) : ZMod d) * ((e : ℕ) : ZMod d) *
          (-((b : ℤ) : ZMod d) * u_inv)
        = ((b : ℤ) : ZMod d) - ((b : ℤ) : ZMod d) *
          ((((σ : ℤ) : ZMod d) * ((e : ℕ) : ZMod d)) * u_inv) := by ring
      _ = ((b : ℤ) : ZMod d) - ((b : ℤ) : ZMod d) * 1 := by rw [hmul_inv]
      _ = 0 := by ring

-- === 7. Main core theorem ===

private lemma asymp_err_eventually {C ε δ η : ℝ} (hCpos : 0 < C) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16) (hη1 : η < 1) :
    ∀ᶠ X : ℝ in Filter.atTop,
      C * X ^ (1 - 2 * δ) * (Real.log (2 * X ^ 2)) ^ 2 / ((1 - η) * Real.log X) +
        (X / (Real.log X) ^ 3 + 1) + X ^ ((1 / 4 : ℝ) - δ) ≤
      (ε / 2) * (2 * C2) * X / (Real.log X) ^ 2 := by
  obtain ⟨hC2pos, _⟩ := C2_pos_and_tendsto
  have h1 : ∀ᶠ X : ℝ in Filter.atTop,
      C * X ^ (1 - 2 * δ) * (Real.log (2 * X ^ 2)) ^ 2 / ((1 - η) * Real.log X) ≤
        (ε / 6) * (2 * C2) * X / (Real.log X) ^ 2 := by
    have h1e : 0 < 1 - η := by linarith
    have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 2 * δ / 3 by positivity)).bound
      (show 0 < ((ε / 6) * (2 * C2) * (1 - η) / (9 * C)) ^ ((1 : ℝ) / 3) by positivity)
    filter_upwards [hlo, Filter.eventually_ge_atTop (Real.exp 4)] with X hX hXe
    have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXe
    have hℓ4 : 4 ≤ Real.log X := by rw [Real.le_log_iff_exp_le hXpos]; exact hXe
    have hℓpos : 0 < Real.log X := by linarith
    rw [Real.norm_of_nonneg hℓpos.le, Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hX
    set A : ℝ := (ε / 6) * (2 * C2) * (1 - η) / (9 * C)
    have hApos : 0 < A := by positivity
    have hcube : (Real.log X) ^ 3 ≤ A * X ^ (2 * δ) := by
      have h3 := pow_le_pow_left₀ hℓpos.le hX 3
      rw [mul_pow, ← Real.rpow_natCast (A ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hApos.le,
        show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_natCast (X ^ (2 * δ / 3)) 3, ← Real.rpow_mul hXpos.le,
        show 2 * δ / 3 * (3 : ℕ) = 2 * δ by push_cast; ring] at h3
      exact h3
    have hlog2X2 : Real.log (2 * X ^ 2) ≤ 3 * Real.log X := by
      rw [Real.log_mul (by norm_num) (pow_pos hXpos 2).ne', Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      push_cast; linarith
    have hlog2_sq : (Real.log (2 * X ^ 2)) ^ 2 ≤ 9 * (Real.log X) ^ 2 := by
      have hnn : 0 ≤ Real.log (2 * X ^ 2) := Real.log_nonneg (by
        have : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (4 : ℝ)]) hXe
        nlinarith)
      nlinarith
    have hX_split : X ^ (1 - 2 * δ) * X ^ (2 * δ) = X := by
      rw [← Real.rpow_add hXpos]; ring_nf; exact Real.rpow_one X
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hA_eq : 9 * C * A = (ε / 6) * (2 * C2) * (1 - η) := by
      dsimp [A]; field_simp [hCpos.ne']
    calc C * X ^ (1 - 2 * δ) * (Real.log (2 * X ^ 2)) ^ 2 * (Real.log X) ^ 2
        ≤ C * X ^ (1 - 2 * δ) * (9 * (Real.log X) ^ 2) * (Real.log X) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2_sq (by positivity)) (sq_nonneg _)
      _ = 9 * C * X ^ (1 - 2 * δ) * (Real.log X) ^ 3 * Real.log X := by ring
      _ ≤ 9 * C * X ^ (1 - 2 * δ) * (A * X ^ (2 * δ)) * Real.log X :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by positivity)) hℓpos.le
      _ = (9 * C * A) * (X ^ (1 - 2 * δ) * X ^ (2 * δ)) * Real.log X := by ring
      _ = (ε / 6) * (2 * C2) * X * ((1 - η) * Real.log X) := by rw [hA_eq, hX_split]; ring
  have h2 : ∀ᶠ X : ℝ in Filter.atTop,
      X / (Real.log X) ^ 3 + 1 ≤ (ε / 6) * (2 * C2) * X / (Real.log X) ^ 2 := by
    have hL := Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (2 / ((ε / 6) * (2 * C2))))
    have hX2 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (show 0 < ((ε / 12) * (2 * C2)) ^ ((1 : ℝ) / 2) by positivity)
    filter_upwards [hL, hX2, Filter.eventually_ge_atTop (10 : ℝ)] with X hXL hXX hX10
    have hXpos : 0 < X := by linarith
    have hℓ2 : 2 ≤ Real.log X := le_trans (le_max_left _ _) hXL
    have hℓpos : 0 < Real.log X := by linarith
    have hp1 : X / (Real.log X) ^ 3 ≤ (ε / 12) * (2 * C2) * X / (Real.log X) ^ 2 := by
      have hge : 2 / ((ε / 6) * (2 * C2)) ≤ Real.log X := le_trans (le_max_right _ _) hXL
      rw [div_le_iff₀ (by positivity)] at hge
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hstep : 1 ≤ (ε / 12) * (2 * C2) * Real.log X := by linarith
      have : X * (Real.log X) ^ 2 ≤ ((ε / 12) * (2 * C2) * Real.log X) * (X * (Real.log X) ^ 2) := by
        nlinarith [mul_nonneg hXpos.le (sq_nonneg (Real.log X))]
      linarith
    have hp2 : (1 : ℝ) ≤ (ε / 12) * (2 * C2) * X / (Real.log X) ^ 2 := by
      rw [Real.norm_of_nonneg hℓpos.le, Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hXX
      have hsq := pow_le_pow_left₀ hℓpos.le hXX 2
      set B : ℝ := (ε / 12) * (2 * C2)
      have hBpos : 0 < B := by positivity
      rw [mul_pow, ← Real.rpow_natCast (B ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hBpos.le,
        show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_natCast (X ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hXpos.le,
        show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
      rw [le_div_iff₀ (by positivity)]; linarith
    have heq : ε / 12 * (2 * C2) * X / (Real.log X) ^ 2 + ε / 12 * (2 * C2) * X / (Real.log X) ^ 2 =
        ε / 6 * (2 * C2) * X / (Real.log X) ^ 2 := by ring
    linarith
  have h3 : ∀ᶠ X : ℝ in Filter.atTop,
      X ^ ((1 / 4 : ℝ) - δ) ≤ (ε / 6) * (2 * C2) * X / (Real.log X) ^ 2 := by
    have hX2 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (show 0 < ((ε / 6) * (2 * C2)) ^ ((1 : ℝ) / 2) by positivity)
    filter_upwards [hX2, Filter.eventually_ge_atTop (Real.exp 2)] with X hXX hXe
    have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXe
    have hX1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hXe
    have hℓ2 : 2 ≤ Real.log X := by rw [Real.le_log_iff_exp_le hXpos]; exact hXe
    have hℓpos : 0 < Real.log X := by linarith
    rw [Real.norm_of_nonneg hℓpos.le, Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hXX
    have hsq := pow_le_pow_left₀ hℓpos.le hXX 2
    set B : ℝ := (ε / 6) * (2 * C2)
    have hBpos : 0 < B := by positivity
    rw [mul_pow, ← Real.rpow_natCast (B ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hBpos.le,
      show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast (X ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hXpos.le,
      show (1 : ℝ) / 4 * (2 : ℕ) = (1 : ℝ) / 2 by norm_num] at hsq
    rw [le_div_iff₀ (by positivity)]
    have hle : X ^ ((1 / 4 : ℝ) - δ) * X ^ ((1 : ℝ) / 2) ≤ X := by
      rw [← Real.rpow_add hXpos]
      calc X ^ ((1 / 4 : ℝ) - δ + 1 / 2) ≤ X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = X := Real.rpow_one X
    calc X ^ ((1 / 4 : ℝ) - δ) * (Real.log X) ^ 2
        ≤ X ^ ((1 / 4 : ℝ) - δ) * (B * X ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hXpos.le _)
      _ = B * (X ^ ((1 / 4 : ℝ) - δ) * X ^ ((1 : ℝ) / 2)) := by ring
      _ ≤ B * X := mul_le_mul_of_nonneg_left hle hBpos.le
  filter_upwards [h1, h2, h3] with X hX1 hX2 hX3
  have heq : ε / 6 * (2 * C2) * X / (Real.log X) ^ 2 + ε / 6 * (2 * C2) * X / (Real.log X) ^ 2 +
      ε / 6 * (2 * C2) * X / (Real.log X) ^ 2 = ε / 2 * (2 * C2) * X / (Real.log X) ^ 2 := by ring
  linarith

set_option maxHeartbeats 1600000 in
theorem coreI
    (hGRH_AP : ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    (by
      classical
      exact
        let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
        let Sstar : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
        let rho : ℕ → ℝ := fun e => ∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
        ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
        ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
          ∀ (e : ℕ) (b : ℤ) (σ : ℤ), 1 ≤ e → b ≠ 0 → Nat.Coprime e (Int.natAbs b) → Even (b * (e:ℤ)) → (σ = 1 ∨ σ = -1) →
            (((Finset.Ioc (Nat.floor ((1 - t) * X)) (Nat.floor X)).filter (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (e:ℤ) * (q:ℤ))))).card : ℝ) ≤ (4 + ε) * Sstar b * rho e * (t * X) / (Real.log X)^2) := by
  classical
  obtain ⟨C0, hC0pos, hAP⟩ := hGRH_AP
  set C : ℝ := 2 * C0
  have hCpos : 0 < C := by positivity
  obtain ⟨hC2pos, _⟩ := C2_pos_and_tendsto
  intro C₂ Sstar rho t ht0 ht2 ε hε
  -- Choose small parameters δ and η depending only on ε
  set δ : ℝ := min (1 / 16) (ε / 400)
  set η : ℝ := min (1 / 16) (ε / 400)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ16 : δ ≤ 1 / 16 := min_le_left _ _
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη16 : η ≤ 1 / 16 := min_le_left _ _
  have hη1 : η < 1 := by linarith
  have hmain_const : 4 / ((1 - η) ^ 4 * (1 - 4 * δ)) ≤ 4 + ε / 4 := by
    have hpos1 : 0 < 1 - η := by linarith
    have hpos2 : 0 < 1 - 4 * δ := by linarith
    have hden_pos : 0 < (1 - η) ^ 4 * (1 - 4 * δ) := by positivity
    rw [div_le_iff₀ hden_pos]
    have hpow4 : 1 - 4 * η ≤ (1 - η) ^ 4 := by nlinarith [sq_nonneg η]
    have hprod_ge : 1 - 4 * η - 4 * δ ≤ (1 - η) ^ 4 * (1 - 4 * δ) := by nlinarith
    have h1 : (4 + ε / 4) * (1 - 4 * η - 4 * δ) ≤ (4 + ε / 4) * ((1 - η) ^ 4 * (1 - 4 * δ)) :=
      mul_le_mul_of_nonneg_left hprod_ge (by linarith)
    have h2 : 4 ≤ (4 + ε / 4) * (1 - 4 * η - 4 * δ) := by
      have hηε : η ≤ ε / 400 := min_le_right _ _
      have hδε : δ ≤ ε / 400 := min_le_right _ _
      nlinarith
    linarith
  obtain ⟨Z0, hZ0_2, hG1_lo⟩ := G1_asymp_lower hη0 hη1
  -- Asymptotic thresholds for X
  have hev_z : ∀ᶠ X : ℝ in Filter.atTop,
      (Z0 : ℝ) + 2 ≤ (X / 2) ^ ((1 / 4 : ℝ) - δ) := by
    have h1 : Filter.Tendsto (fun X : ℝ => (X / 2) ^ ((1 / 4 : ℝ) - δ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 4 - δ)).comp
        (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
    exact h1.eventually_ge_atTop ((Z0 : ℝ) + 2)
  have hev_log_q : ∀ᶠ X : ℝ in Filter.atTop,
      3 * Real.log (Real.log X) ≤ η * Real.log X := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound (show 0 < η / 3 by positivity)
    have h2 : ∀ᶠ X : ℝ in Filter.atTop, ‖Real.log (Real.log X)‖ ≤ η / 3 * ‖(Real.log X) ^ (1 : ℝ)‖ :=
      Real.tendsto_log_atTop.eventually h1
    filter_upwards [h2, Filter.eventually_ge_atTop (Real.exp 2)] with X hX hX2
    have hℓ2 : 2 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hX2)]; exact hX2
    have hℓ_pos : 0 < Real.log X := by linarith
    have hlogℓ_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hlogℓ_nn, Real.rpow_one, Real.norm_of_nonneg hℓ_pos.le] at hX
    linarith
  have hev_z_log : ∀ᶠ X : ℝ in Filter.atTop,
      Real.log 4 ≤ η * ((1 / 4 - δ) * Real.log X) := by
    have h1 := Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 4 / (η * (1 / 4 - δ)))
    filter_upwards [h1] with X hX
    have hpos : 0 < η * (1 / 4 - δ) := mul_pos hη0 (by linarith)
    have h2 := (div_le_iff₀ hpos).mp hX
    linarith
  have hev_err := asymp_err_eventually hCpos (mul_pos hε ht0) hδ0 hδ16 hη1
  have hev_one : ∀ᶠ X : ℝ in Filter.atTop, 4 + ε / 4 ≤ ε / 4 * t * X := by
    filter_upwards [Filter.eventually_ge_atTop ((4 + ε / 4) / (ε / 4 * t))] with X hX
    rwa [div_le_iff₀ (by positivity), mul_comm] at hX
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    (((((hev_z.and hev_log_q).and hev_z_log).and hev_err).and hev_one).and (Filter.eventually_ge_atTop (max 100 (Real.exp 4))))
  refine ⟨X0, fun X hX e b σ he hb hcop_eb _ hσ => ?_⟩
  obtain ⟨⟨⟨⟨⟨hXz, hXlogq⟩, hXzlog⟩, hXerr⟩, hXone⟩, hXbig⟩ := hX0 X hX
  have hX100 : 100 ≤ X := le_trans (le_max_left _ _) hXbig
  have hXe4 : Real.exp 4 ≤ X := le_trans (le_max_right _ _) hXbig
  have hXpos : 0 < X := by linarith
  have hℓ4 : 4 ≤ Real.log X := by rw [Real.le_log_iff_exp_le hXpos]; exact hXe4
  have hℓpos : 0 < Real.log X := by linarith
  set N : ℕ := Nat.floor X
  have hNX_le : (N : ℝ) ≤ X := Nat.floor_le hXpos.le
  have hX_lt_N1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hN_ge_half : X / 2 ≤ (N : ℝ) := by linarith
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  set N' : ℕ := Nat.floor ((1 - t) * X)
  have hN'X_le : (N' : ℝ) ≤ (1 - t) * X := Nat.floor_le (by nlinarith)
  have hX_lt_N'1 : (1 - t) * X < (N' : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN'2 : 2 ≤ N' := by
    have : (2 : ℝ) ≤ (N' : ℝ) := by nlinarith
    exact_mod_cast this
  have hN'N : N' ≤ N := Nat.floor_le_floor (by nlinarith)
  have hN'pos : (0 : ℝ) < (N' : ℝ) := by
    have : (2 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'2
    linarith
  have hNN'_le : (N : ℝ) - (N' : ℝ) ≤ t * X + 1 := by nlinarith
  have hNN'_nn : (0 : ℝ) ≤ (N : ℝ) - (N' : ℝ) := by
    have : (N' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN'N
    linarith
  set z : ℕ := Nat.floor ((N : ℝ) ^ ((1 / 4 : ℝ) - δ))
  have hz_le : (z : ℝ) ≤ (N : ℝ) ^ ((1 / 4 : ℝ) - δ) := Nat.floor_le (by positivity)
  have hz_le_X : (z : ℝ) ≤ X ^ ((1 / 4 : ℝ) - δ) :=
    le_trans hz_le (Real.rpow_le_rpow hNpos.le hNX_le (by linarith))
  have hz_ge_Z0 : Z0 ≤ z := by
    have h1 : (Z0 : ℝ) + 2 ≤ (N : ℝ) ^ ((1 / 4 : ℝ) - δ) :=
      le_trans hXz (Real.rpow_le_rpow (by linarith) hN_ge_half (by linarith))
    have h2 : (Z0 : ℝ) + 1 < (z : ℝ) := by linarith [Nat.lt_floor_add_one ((N : ℝ) ^ ((1 / 4 : ℝ) - δ))]
    have h3 : (Z0 : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast h3
  have hz2 : 2 ≤ z := le_trans hZ0_2 hz_ge_Z0
  have hz_ge_half : (1 / 2 : ℝ) * (X / 2) ^ ((1 / 4 : ℝ) - δ) ≤ (z : ℝ) := by
    have h1 : (X / 2) ^ ((1 / 4 : ℝ) - δ) ≤ (N : ℝ) ^ ((1 / 4 : ℝ) - δ) :=
      Real.rpow_le_rpow (by linarith) hN_ge_half (by linarith)
    have h2 : (X / 2) ^ ((1 / 4 : ℝ) - δ) - 1 < (z : ℝ) := by
      linarith [Nat.lt_floor_add_one ((N : ℝ) ^ ((1 / 4 : ℝ) - δ))]
    have h3 : (2 : ℝ) ≤ (X / 2) ^ ((1 / 4 : ℝ) - δ) := by
      have : (2 : ℝ) ≤ (Z0 : ℝ) := by exact_mod_cast hZ0_2
      linarith
    linarith
  have hlogz_lo : (1 - η) * ((1 / 4 - δ) * Real.log X) ≤ Real.log (z : ℝ) := by
    have h1 := Real.log_le_log (by positivity : 0 < (1 / 2 : ℝ) * (X / 2) ^ ((1 / 4 : ℝ) - δ)) hz_ge_half
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith), Real.log_div hXpos.ne' (by norm_num)] at h1
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [hlog_half] at h1
    nlinarith only [h1, hXzlog, hlog2_pos, hlog4_eq, hδ0, hδ16, hη0, hη16]
  -- Set m = e * |b| and relate Sstar b * rho e
  set m : ℕ := e * Int.natAbs b
  have hm0 : m ≠ 0 := mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hb)
  set S_be : ℝ := 2 * C2 * ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hS_be_eq : S_be = (2 * C2 * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    dsimp [S_be, m]
    rw [Nat.primeFactors_mul (by omega) (Int.natAbs_ne_zero.mpr hb), Finset.filter_union,
      Finset.prod_union ((Nat.Coprime.disjoint_primeFactors hcop_eb).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    ring
  have hS_be_ge : 2 * C2 ≤ S_be := by
    dsimp [S_be]
    have hprod_ge : ∀ s : Finset ℕ, (∀ p ∈ s, 2 < p) →
        (1 : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.prod_insert hat]
        have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 3 ≤ a by have := hs a (Finset.mem_insert_self a t); omega)
        have ha_ge : (1 : ℝ) ≤ ((a : ℝ) - 1) / ((a : ℝ) - 2) := by
          rw [one_le_div (by linarith only [ha3])]; linarith only [ha3]
        have ht_ge := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
        nlinarith only [ha_ge, ht_ge]
    have h1 := hprod_ge (m.primeFactors.filter (fun p => 2 < p)) (fun p hp => (Finset.mem_filter.mp hp).2)
    nlinarith only [h1, hC2pos]
  -- Lower bound on Gset m z
  have hG_lo : (1 - η) ^ 3 * (1 / 4 - δ) * Real.log X / S_be ≤ Gset m z := by
    have h1 := hG1_lo z hz_ge_Z0
    have h2 := G1_le_mul_Gset (z := z) hm0
    have h3 : (1 - η) ^ 2 / (2 * C2) * Real.log (z : ℝ) ≤
        (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * Gset m z :=
      le_trans h1 h2
    have h4 : (1 - η) ^ 2 * Real.log (z : ℝ) ≤ S_be * Gset m z := by
      have hm := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * C2)
      have hl : 2 * C2 * ((1 - η) ^ 2 / (2 * C2) * Real.log (z : ℝ)) = (1 - η) ^ 2 * Real.log (z : ℝ) := by
        field_simp [hC2pos.ne']
      have hr : 2 * C2 * ((∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * Gset m z) =
          S_be * Gset m z := by dsimp [S_be]; ring
      linarith only [hm, hl, hr]
    have hSpos : 0 < S_be := lt_of_lt_of_le (by positivity) hS_be_ge
    rw [div_le_iff₀ hSpos, mul_comm (Gset m z) S_be]
    have h5 : (1 - η) ^ 3 * (1 / 4 - δ) * Real.log X ≤ (1 - η) ^ 2 * Real.log (z : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlogz_lo (by positivity : (0 : ℝ) ≤ (1 - η) ^ 2)
      linarith only [hm]
    exact le_trans h5 h4
  -- Expand Selberg sieve sum S_sieve
  set D := Dset m z
  set S_sieve : ℝ := ∑ k ∈ Finset.Ioc N' N,
    ArithmeticFunction.vonMangoldt k *
      (∑ d ∈ D.filter (fun d : ℕ => (d : ℤ) ∣ b + σ * (e : ℤ) * (k : ℤ)), selbergLam m z d) ^ 2
  have hS_sieve_upper : S_sieve ≤ ((N : ℝ) - (N' : ℝ)) / Gset m z +
      C * X ^ (1 - 2 * δ) * (Real.log (2 * X ^ 2)) ^ 2 := by
    have hexp : S_sieve = ∑ d₁ ∈ D, ∑ d₂ ∈ D, selbergLam m z d₁ * selbergLam m z d₂ *
        ∑ k ∈ (Finset.Ioc N' N).filter (fun k : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ b + σ * (e : ℤ) * (k : ℤ)),
          ArithmeticFunction.vonMangoldt k := by
      dsimp [S_sieve]
      have hterm : ∀ k ∈ Finset.Ioc N' N,
          ArithmeticFunction.vonMangoldt k *
            (∑ d ∈ D.filter (fun d : ℕ => (d : ℤ) ∣ b + σ * (e : ℤ) * (k : ℤ)), selbergLam m z d) ^ 2 =
          ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ b + σ * (e : ℤ) * (k : ℤ) then
              selbergLam m z d₁ * selbergLam m z d₂ * ArithmeticFunction.vonMangoldt k
            else 0 := by
        intro k _
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        by_cases h1 : (d₁ : ℤ) ∣ b + σ * (e : ℤ) * (k : ℤ)
        · simp only [h1, ↓reduceIte]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          have hlcm_dvd : (((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ b + σ * (e : ℤ) * (k : ℤ)) ↔
              ((d₂ : ℤ) ∣ b + σ * (e : ℤ) * (k : ℤ)) := by
            rw [Int.natCast_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]
            exact and_iff_right (Int.natCast_dvd.mp h1)
          simp only [hlcm_dvd]; split_ifs <;> ring
        · simp only [h1, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun d₂ _ => ?_
          have hnot : ¬(((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ b + σ * (e : ℤ) * (k : ℤ)) := fun hd =>
            h1 (Int.natCast_dvd.mpr (Nat.lcm_dvd_iff.mp (Int.natCast_dvd.mp hd)).1)
          simp only [hnot, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [hexp]
    have hsplit_main : ∑ d₁ ∈ D, ∑ d₂ ∈ D, selbergLam m z d₁ * selbergLam m z d₂ *
          ∑ k ∈ (Finset.Ioc N' N).filter (fun k : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ b + σ * (e : ℤ) * (k : ℤ)),
            ArithmeticFunction.vonMangoldt k =
        ((N : ℝ) - (N' : ℝ)) * (∑ d₁ ∈ D, ∑ d₂ ∈ D, selbergLam m z d₁ * selbergLam m z d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) +
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, selbergLam m z d₁ * selbergLam m z d₂ *
          ((∑ k ∈ (Finset.Ioc N' N).filter (fun k : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ b + σ * (e : ℤ) * (k : ℤ)),
            ArithmeticFunction.vonMangoldt k) - ((N : ℝ) - (N' : ℝ)) / ((Nat.lcm d₁ d₂).totient : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => by ring
    rw [hsplit_main, selberg_quad_eq hz2, mul_one_div]
    refine add_le_add le_rfl ?_
    have hrem_pair : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
        selbergLam m z d₁ * selbergLam m z d₂ *
          ((∑ k ∈ (Finset.Ioc N' N).filter (fun k : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ b + σ * (e : ℤ) * (k : ℤ)),
            ArithmeticFunction.vonMangoldt k) - ((N : ℝ) - (N' : ℝ)) / ((Nat.lcm d₁ d₂).totient : ℝ)) ≤
        C * Real.sqrt (N : ℝ) * (Real.log (2 * X ^ 2)) ^ 2 := by
      intro d₁ hd₁ d₂ hd₂
      set q := Nat.lcm d₁ d₂
      have hd₁_odd := (Finset.mem_filter.mp hd₁).2.1
      have hd₂_odd := (Finset.mem_filter.mp hd₂).2.1
      have hd₁0 : d₁ ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd₁_odd
      have hd₂0 : d₂ ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd₂_odd
      have hq_pos : 0 < q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁0 hd₂0)
      have hq_cop : Nat.Coprime q m := by
        have h1 := (Finset.mem_filter.mp hd₁).2.2.2
        have h2 := (Finset.mem_filter.mp hd₂).2.2.2
        exact (h1.mul_left h2).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
      have hq_cop_e : Nat.Coprime q e := hq_cop.coprime_dvd_right (dvd_mul_right e _)
      have hq_cop_b : Nat.Coprime q (Int.natAbs b) := hq_cop.coprime_dvd_right (dvd_mul_left _ e)
      obtain ⟨a, ha_cop, ha_iff⟩ := linear_congr_residue hq_pos hσ hq_cop_e hq_cop_b
      have hfilt_eq : (Finset.Ioc N' N).filter (fun k : ℕ => ((q : ℕ) : ℤ) ∣ b + σ * (e : ℤ) * (k : ℤ)) =
          (Finset.Ioc N' N).filter (fun k : ℕ => k % q = a % q) := by
        ext k; simp only [Finset.mem_filter, ha_iff]
      rw [hfilt_eq]
      have hap := hAP q a N hq_pos ha_cop hN2
      have hap' := hAP q a N' hq_pos ha_cop hN'2
      have hq_le_X : (q : ℝ) ≤ X := by
        have h1 : q ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hd₁0) (Nat.pos_of_ne_zero hd₂0))
          (Nat.lcm_dvd_mul d₁ d₂)
        have h2 : d₁ ≤ z := (Finset.mem_range.mp (Finset.mem_filter.mp hd₁).1).le
        have h3 : d₂ ≤ z := (Finset.mem_range.mp (Finset.mem_filter.mp hd₂).1).le
        have h4 : (q : ℝ) ≤ (z : ℝ) ^ 2 := by
          have : q ≤ z * z := le_trans h1 (Nat.mul_le_mul h2 h3)
          rw [sq]; exact_mod_cast this
        have h5 : (z : ℝ) ^ 2 ≤ X ^ ((1 : ℝ) / 2) := by
          calc (z : ℝ) ^ 2 ≤ (X ^ ((1 / 4 : ℝ) - δ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le_X 2
            _ = X ^ (2 * ((1 / 4 : ℝ) - δ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
            _ ≤ X ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have h6 : X ^ ((1 : ℝ) / 2) ≤ X := by
          calc X ^ ((1 : ℝ) / 2) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = X := Real.rpow_one X
        linarith
      have hN'N_R : (N' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN'N
      have hlog_le : Real.log (2 * (q : ℝ) * (N : ℝ)) ≤ Real.log (2 * X ^ 2) := by
        refine Real.log_le_log (by positivity) ?_
        have hmul : (q : ℝ) * (N : ℝ) ≤ X * X := mul_le_mul hq_le_X hNX_le hNpos.le hXpos.le
        nlinarith only [hmul]
      have hlog_le' : Real.log (2 * (q : ℝ) * (N' : ℝ)) ≤ Real.log (2 * X ^ 2) := by
        refine Real.log_le_log (by positivity) ?_
        have hmul : (q : ℝ) * (N' : ℝ) ≤ X * X :=
          mul_le_mul hq_le_X (le_trans hN'N_R hNX_le) hN'pos.le hXpos.le
        nlinarith only [hmul]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
      have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) * (N : ℝ)) := by
        refine Real.log_nonneg ?_
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hN_ge_half, hX100]
        nlinarith only [hq1, hN1]
      have hlog_nn' : 0 ≤ Real.log (2 * (q : ℝ) * (N' : ℝ)) := by
        refine Real.log_nonneg ?_
        have hN1 : (1 : ℝ) ≤ (N' : ℝ) := by
          have : (2 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'2
          linarith
        nlinarith only [hq1, hN1]
      have hlam1 : |selbergLam m z d₁| ≤ 1 := selbergLam_abs_le_one hz2 hd₁
      have hlam2 : |selbergLam m z d₂| ≤ 1 := selbergLam_abs_le_one hz2 hd₂
      have hsplitI : (∑ k ∈ (Finset.Ioc N' N).filter (fun k : ℕ => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) =
          (∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => k % q = a % q),
            ArithmeticFunction.vonMangoldt k) -
          (∑ k ∈ (Finset.range (N' + 1)).filter (fun k : ℕ => k % q = a % q),
            ArithmeticFunction.vonMangoldt k) := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.Ico_add_one_add_one_eq_Ioc,
          Finset.sum_Ico_eq_sub _ (Nat.add_le_add_right hN'N 1)]
      set Rval : ℝ := (∑ k ∈ (Finset.Ioc N' N).filter (fun k : ℕ => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - ((N : ℝ) - (N' : ℝ)) / (q.totient : ℝ)
      have hsqN' : Real.sqrt (N' : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hN'N_R
      have hRabs : |Rval| ≤ C * Real.sqrt (N : ℝ) * (Real.log (2 * X ^ 2)) ^ 2 := by
        have hb1 : C0 * Real.sqrt (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 ≤
            C0 * Real.sqrt (N : ℝ) * (Real.log (2 * X ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) (by positivity)
        have hb2 : C0 * Real.sqrt (N' : ℝ) * (Real.log (2 * (q : ℝ) * (N' : ℝ))) ^ 2 ≤
            C0 * Real.sqrt (N : ℝ) * (Real.log (2 * X ^ 2)) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqN' hC0pos.le)
            (pow_le_pow_left₀ hlog_nn' hlog_le' 2) (sq_nonneg _) (by positivity)
        have hReq : Rval =
            ((∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => k % q = a % q),
              ArithmeticFunction.vonMangoldt k) - (N : ℝ) / (q.totient : ℝ)) -
            ((∑ k ∈ (Finset.range (N' + 1)).filter (fun k : ℕ => k % q = a % q),
              ArithmeticFunction.vonMangoldt k) - (N' : ℝ) / (q.totient : ℝ)) := by
          simp only [Rval]; rw [hsplitI, sub_div]; ring
        rw [hReq]
        have h1 := abs_le.mp hap
        have h2 := abs_le.mp hap'
        have hCeq : C * Real.sqrt (N : ℝ) * (Real.log (2 * X ^ 2)) ^ 2 =
            C0 * Real.sqrt (N : ℝ) * (Real.log (2 * X ^ 2)) ^ 2 +
              C0 * Real.sqrt (N : ℝ) * (Real.log (2 * X ^ 2)) ^ 2 := by simp only [C]; ring
        rw [abs_le, hCeq]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      calc selbergLam m z d₁ * selbergLam m z d₂ * Rval
          ≤ |selbergLam m z d₁ * selbergLam m z d₂ * Rval| := le_abs_self _
        _ = |selbergLam m z d₁| * |selbergLam m z d₂| * |Rval| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * (C * Real.sqrt (N : ℝ) * (Real.log (2 * X ^ 2)) ^ 2) := by
            have h12 : |selbergLam m z d₁| * |selbergLam m z d₂| ≤ 1 * 1 :=
              mul_le_mul hlam1 hlam2 (abs_nonneg _) zero_le_one
            exact mul_le_mul h12 hRabs (abs_nonneg _) (by norm_num)
        _ = C * Real.sqrt (N : ℝ) * (Real.log (2 * X ^ 2)) ^ 2 := by ring
    have hDcard : (D.card : ℝ) ≤ (z : ℝ) := by
      have : D.card ≤ (Finset.range z).card := Finset.card_filter_le _ _
      rw [Finset.card_range] at this; exact_mod_cast this
    calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, _
        ≤ ∑ _d₁ ∈ D, ∑ _d₂ ∈ D, (C * Real.sqrt (N : ℝ) * (Real.log (2 * X ^ 2)) ^ 2) :=
          Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hrem_pair d₁ hd₁ d₂ hd₂
      _ = (D.card : ℝ) ^ 2 * (C * Real.sqrt (N : ℝ) * (Real.log (2 * X ^ 2)) ^ 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (z : ℝ) ^ 2 * (C * Real.sqrt X * (Real.log (2 * X ^ 2)) ^ 2) := by
          have hsqN : Real.sqrt (N : ℝ) ≤ Real.sqrt X := Real.sqrt_le_sqrt hNX_le
          have h1 : (D.card : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hDcard 2
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqN hCpos.le) (sq_nonneg _))
            (by positivity) (by positivity)
      _ ≤ C * X ^ (1 - 2 * δ) * (Real.log (2 * X ^ 2)) ^ 2 := by
          have hz2_le : (z : ℝ) ^ 2 * Real.sqrt X ≤ X ^ (1 - 2 * δ) := by
            calc (z : ℝ) ^ 2 * Real.sqrt X
                ≤ (X ^ ((1 / 4 : ℝ) - δ)) ^ 2 * X ^ ((1 : ℝ) / 2) := by
                  rw [← Real.sqrt_eq_rpow]
                  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le_X 2) (Real.sqrt_nonneg _)
              _ = X ^ (2 * ((1 / 4 : ℝ) - δ)) * X ^ ((1 : ℝ) / 2) := by
                  rw [← Real.rpow_natCast (X ^ ((1 / 4 : ℝ) - δ)) 2, ← Real.rpow_mul hXpos.le]
                  congr 2; push_cast; ring
              _ = X ^ (1 - 2 * δ) := by rw [← Real.rpow_add hXpos]; congr 1; ring
          have hnn : 0 ≤ C * (Real.log (2 * X ^ 2)) ^ 2 := by positivity
          calc (z : ℝ) ^ 2 * (C * Real.sqrt X * (Real.log (2 * X ^ 2)) ^ 2)
              = ((z : ℝ) ^ 2 * Real.sqrt X) * (C * (Real.log (2 * X ^ 2)) ^ 2) := by ring
            _ ≤ X ^ (1 - 2 * δ) * (C * (Real.log (2 * X ^ 2)) ^ 2) := mul_le_mul_of_nonneg_right hz2_le hnn
            _ = C * X ^ (1 - 2 * δ) * (Real.log (2 * X ^ 2)) ^ 2 := by ring
  -- Split target prime set Q into Q1 (small q), Q2 (small b + σ e q), Q3 (main bulk)
  set Q : Finset ℕ := (Finset.Ioc N' N).filter (fun q : ℕ => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (e : ℤ) * (q : ℤ))))
  set Q1 : Finset ℕ := Q.filter (fun q : ℕ => (q : ℝ) ≤ X / (Real.log X) ^ 3)
  set Q2 : Finset ℕ := Q.filter (fun q : ℕ => Int.toNat (b + σ * (e : ℤ) * (q : ℤ)) < z)
  set Q3 : Finset ℕ := Q.filter (fun q : ℕ => X / (Real.log X) ^ 3 < (q : ℝ) ∧ z ≤ Int.toNat (b + σ * (e : ℤ) * (q : ℤ)))
  have hQ_sub : Q ⊆ Q1 ∪ (Q2 ∪ Q3) := by
    intro q hq
    by_cases h1 : (q : ℝ) ≤ X / (Real.log X) ^ 3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h1⟩)
    · push Not at h1
      by_cases h2 : Int.toNat (b + σ * (e : ℤ) * (q : ℤ)) < z
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h2⟩))
      · push Not at h2
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h1, h2⟩))
  have hQ_card : (Q.card : ℝ) ≤ (Q1.card : ℝ) + (Q2.card : ℝ) + (Q3.card : ℝ) := by
    have h1 : Q.card ≤ Q1.card + (Q2.card + Q3.card) :=
      le_trans (Finset.card_le_card hQ_sub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have h1R : (Q.card : ℝ) ≤ (Q1.card : ℝ) + ((Q2.card : ℝ) + (Q3.card : ℝ)) := by exact_mod_cast h1
    linarith only [h1R]
  have hQ1_card : (Q1.card : ℝ) ≤ X / (Real.log X) ^ 3 + 1 := by
    have hsub : Q1 ⊆ Finset.range (Nat.floor (X / (Real.log X) ^ 3) + 1) := by
      intro q hq
      have hle := (Finset.mem_filter.mp hq).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle))
    have h1 : Q1.card ≤ Nat.floor (X / (Real.log X) ^ 3) + 1 := by
      simpa using Finset.card_le_card hsub
    have h2 : (Nat.floor (X / (Real.log X) ^ 3) : ℝ) ≤ X / (Real.log X) ^ 3 :=
      Nat.floor_le (by positivity)
    have h1R : (Q1.card : ℝ) ≤ (Nat.floor (X / (Real.log X) ^ 3) : ℝ) + 1 := by exact_mod_cast h1
    linarith only [h1R, h2]
  have hQ2_card : (Q2.card : ℝ) ≤ X ^ ((1 / 4 : ℝ) - δ) := by
    let ψ : ℕ → ℕ := fun q => Int.toNat (b + σ * (e : ℤ) * (q : ℤ))
    have hmaps : ∀ q ∈ Q2, ψ q ∈ Finset.range z := fun q hq =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
    have hinj : Set.InjOn ψ Q2 := by
      intro q₁ hq₁ q₂ hq₂ heq
      have hp₁ : (ψ q₁).Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2.2
      have hp₂ : (ψ q₂).Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2.2
      have hpos₁ : 0 < b + σ * (e : ℤ) * (q₁ : ℤ) := by
        by_contra hle; push Not at hle
        have h0 : ψ q₁ = 0 := Int.toNat_of_nonpos hle
        rw [h0] at hp₁; exact Nat.not_prime_zero hp₁
      have hpos₂ : 0 < b + σ * (e : ℤ) * (q₂ : ℤ) := by
        by_contra hle; push Not at hle
        have h0 : ψ q₂ = 0 := Int.toNat_of_nonpos hle
        rw [h0] at hp₂; exact Nat.not_prime_zero hp₂
      have heqZ : b + σ * (e : ℤ) * (q₁ : ℤ) = b + σ * (e : ℤ) * (q₂ : ℤ) := by
        rw [← Int.toNat_of_nonneg hpos₁.le, ← Int.toNat_of_nonneg hpos₂.le]
        exact congr_arg (fun n : ℕ => (n : ℤ)) heq
      have hse_ne : σ * (e : ℤ) ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num)
        (Int.natCast_ne_zero.mpr (Nat.ne_of_gt he))
      have hqZ : (q₁ : ℤ) = (q₂ : ℤ) := mul_left_cancel₀ hse_ne (add_left_cancel heqZ)
      exact_mod_cast hqZ
    have h1 : Q2.card ≤ (Finset.range z).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    rw [Finset.card_range] at h1
    exact le_trans (by exact_mod_cast h1) hz_le_X
  have hQ3_card : (Q3.card : ℝ) * ((1 - η) * Real.log X) ≤ S_sieve := by
    have hsub : Q3 ⊆ Finset.Ioc N' N := fun q hq =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hterm : ∀ q ∈ Q3, (1 - η) * Real.log X ≤
        ArithmeticFunction.vonMangoldt q *
          (∑ d ∈ D.filter (fun d : ℕ => (d : ℤ) ∣ b + σ * (e : ℤ) * (q : ℤ)), selbergLam m z d) ^ 2 := by
      intro q hq
      obtain ⟨hqQ, hq_lo, hqz⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, hqpr, hppr⟩ := Finset.mem_filter.mp hqQ
      have hlogq : (1 - η) * Real.log X ≤ Real.log (q : ℝ) := by
        have h1 := Real.log_le_log (by positivity : 0 < X / (Real.log X) ^ 3) hq_lo.le
        rw [Real.log_div hXpos.ne' (pow_pos hℓpos 3).ne', Real.log_pow] at h1
        push_cast at h1; linarith only [h1, hXlogq]
      have honly1 : D.filter (fun d : ℕ => (d : ℤ) ∣ b + σ * (e : ℤ) * (q : ℤ)) = {1} := by
        ext d; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro ⟨hdD, hddvd⟩
          by_contra hdne1
          have hdodd := (Finset.mem_filter.mp hdD).2.1
          have hd0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hdodd
          have hdz : d < z := Finset.mem_range.mp (Finset.mem_filter.mp hdD).1
          have hd_gt1 : 1 < d := by omega
          have hpos_val : 0 < b + σ * (e : ℤ) * (q : ℤ) := by
            by_contra hle; push Not at hle
            have h0 : Int.toNat (b + σ * (e : ℤ) * (q : ℤ)) = 0 := Int.toNat_of_nonpos hle
            rw [h0] at hppr; exact Nat.not_prime_zero hppr
          have hddvd_nat : d ∣ Int.toNat (b + σ * (e : ℤ) * (q : ℤ)) := by
            rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hpos_val.le]
            exact hddvd
          rcases hppr.eq_one_or_self_of_dvd d hddvd_nat with h1 | hself
          · exact hdne1 h1
          · omega
        · rintro rfl
          exact ⟨one_mem_Dset hz2, one_dvd _⟩
      rw [ArithmeticFunction.vonMangoldt_apply_prime hqpr, honly1, Finset.sum_singleton,
        selbergLam_one hz2, one_pow, mul_one]
      exact hlogq
    calc (Q3.card : ℝ) * ((1 - η) * Real.log X)
        = ∑ _q ∈ Q3, ((1 - η) * Real.log X) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ Q3, ArithmeticFunction.vonMangoldt q *
            (∑ d ∈ D.filter (fun d : ℕ => (d : ℤ) ∣ b + σ * (e : ℤ) * (q : ℤ)), selbergLam m z d) ^ 2 :=
          Finset.sum_le_sum hterm
      _ ≤ S_sieve := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ =>
          mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _))
  -- Divide hQ3_card by (1 - η) * log X and combine all bounds
  have hden_pos : 0 < (1 - η) * Real.log X := mul_pos (by linarith only [hη1]) hℓpos
  have hQ3_le : (Q3.card : ℝ) ≤ S_sieve / ((1 - η) * Real.log X) := (le_div_iff₀ hden_pos).mpr hQ3_card
  have hmain_term : ((N : ℝ) - (N' : ℝ)) / Gset m z / ((1 - η) * Real.log X) ≤
      (4 + ε / 2) * S_be * (t * X) / (Real.log X) ^ 2 := by
    have hGpos : 0 < Gset m z := Gset_pos hz2
    have hSpos : 0 < S_be := lt_of_lt_of_le (by positivity) hS_be_ge
    have h1e_pos : 0 < 1 - η := by linarith only [hη1]
    have h4d_pos : 0 < 1 / 4 - δ := by linarith only [hδ16]
    have hY0 : 0 ≤ t * X + 1 := by positivity
    have h1 : ((N : ℝ) - (N' : ℝ)) / Gset m z ≤
        (t * X + 1) / ((1 - η) ^ 3 * (1 / 4 - δ) * Real.log X / S_be) :=
      div_le_div₀ hY0 hNN'_le (by positivity) hG_lo
    have h2 : ((N : ℝ) - (N' : ℝ)) / Gset m z / ((1 - η) * Real.log X) ≤
        ((t * X + 1) / ((1 - η) ^ 3 * (1 / 4 - δ) * Real.log X / S_be)) / ((1 - η) * Real.log X) :=
      div_le_div_of_nonneg_right h1 hden_pos.le
    have h3 : ((t * X + 1) / ((1 - η) ^ 3 * (1 / 4 - δ) * Real.log X / S_be)) / ((1 - η) * Real.log X) =
        (4 / ((1 - η) ^ 4 * (1 - 4 * δ))) * (S_be * (t * X + 1) / (Real.log X) ^ 2) := by
      have h1e : 1 - η ≠ 0 := h1e_pos.ne'
      have h4d : 1 - 4 * δ ≠ 0 := by linarith only [hδ16]
      have h4d' : 1 / 4 - δ ≠ 0 := h4d_pos.ne'
      field_simp [hSpos.ne', hℓpos.ne', h1e, h4d, h4d']
    have h4 : (4 / ((1 - η) ^ 4 * (1 - 4 * δ))) * (S_be * (t * X + 1) / (Real.log X) ^ 2) ≤
        (4 + ε / 4) * (S_be * (t * X + 1) / (Real.log X) ^ 2) :=
      mul_le_mul_of_nonneg_right hmain_const (by positivity)
    have h5 : (4 + ε / 4) * (t * X + 1) ≤ (4 + ε / 2) * (t * X) := by nlinarith only [hXone]
    have h6 : (4 + ε / 4) * (S_be * (t * X + 1) / (Real.log X) ^ 2) ≤
        (4 + ε / 2) * S_be * (t * X) / (Real.log X) ^ 2 := by
      have hL2 : 0 < (Real.log X) ^ 2 := by positivity
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hL2]
      have := mul_le_mul_of_nonneg_left h5 hSpos.le
      nlinarith only [this]
    calc ((N : ℝ) - (N' : ℝ)) / Gset m z / ((1 - η) * Real.log X)
        ≤ _ := h2
      _ = _ := h3
      _ ≤ _ := h4
      _ ≤ _ := h6
  have herr_term : C * X ^ (1 - 2 * δ) * (Real.log (2 * X ^ 2)) ^ 2 / ((1 - η) * Real.log X) +
        (X / (Real.log X) ^ 3 + 1) + X ^ ((1 / 4 : ℝ) - δ) ≤
      (ε / 2) * S_be * (t * X) / (Real.log X) ^ 2 := by
    refine le_trans hXerr ?_
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS_be_ge (show 0 ≤ ε * t / 2 by positivity))
      (div_nonneg hXpos.le (sq_nonneg (Real.log X)))
    have hl : ε * t / 2 * (2 * C2) * (X / (Real.log X) ^ 2) = ε * t / 2 * (2 * C2) * X / (Real.log X) ^ 2 := by ring
    have hr : ε * t / 2 * S_be * (X / (Real.log X) ^ 2) = ε / 2 * S_be * (t * X) / (Real.log X) ^ 2 := by ring
    linarith only [hmul, hl, hr]
  have hQ3_split : (Q3.card : ℝ) ≤ ((N : ℝ) - (N' : ℝ)) / Gset m z / ((1 - η) * Real.log X) +
      C * X ^ (1 - 2 * δ) * (Real.log (2 * X ^ 2)) ^ 2 / ((1 - η) * Real.log X) := by
    have := div_le_div_of_nonneg_right hS_sieve_upper hden_pos.le
    rw [add_div] at this
    exact le_trans hQ3_le this
  have hfinal : (Q.card : ℝ) ≤ (4 + ε) * S_be * (t * X) / (Real.log X) ^ 2 := by
    have heq : (4 + ε / 2) * S_be * (t * X) / (Real.log X) ^ 2 + (ε / 2) * S_be * (t * X) / (Real.log X) ^ 2 =
        (4 + ε) * S_be * (t * X) / (Real.log X) ^ 2 := by ring
    linarith only [hQ_card, hQ1_card, hQ2_card, hQ3_split, hmain_term, herr_term, heq]
  have hgoal_eq : (4 + ε) * S_be * (t * X) / (Real.log X) ^ 2 =
      (4 + ε) * Sstar b * rho e * (t * X) / (Real.log X) ^ 2 := by
    have hSr : S_be = Sstar b * rho e := hS_be_eq
    rw [hSr]; ring
  change (Q.card : ℝ) ≤ (4 + ε) * Sstar b * rho e * (t * X) / (Real.log X) ^ 2
  rw [← hgoal_eq]
  exact hfinal

end KcSatheSieveI

/-- Lemma 5.3(ii) of Karalis--Cleveland in the form used in Section 11.9 (case (5)):
the two-linear-forms sieve bound on an interval `((1-t)X, X]` with `0 < t ≤ 1/2`,
uniform in `e`, `b` and `σ`. -/
theorem KcSatheTarget.sieve_interval : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sstar : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let rho : ℕ → ℝ := fun e => ∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
    ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ (e : ℕ) (b : ℤ) (σ : ℤ), 1 ≤ e → b ≠ 0 → Nat.Coprime e (Int.natAbs b) → Even (b * (e:ℤ)) → (σ = 1 ∨ σ = -1) →
        (((Finset.Ioc (Nat.floor ((1 - t) * X)) (Nat.floor X)).filter (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (e:ℤ) * (q:ℤ))))).card : ℝ) ≤ (4 + ε) * Sstar b * rho e * (t * X) / (Real.log X)^2) := by
  exact KcSatheSieveI.coreI (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)
