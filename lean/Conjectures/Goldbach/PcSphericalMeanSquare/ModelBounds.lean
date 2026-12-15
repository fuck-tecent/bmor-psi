import Conjectures.Goldbach.PcSphericalMeanSquare.SphereBasics
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseFixedShiftApDistribution1
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseErhPrimeMobiusFourier

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MinorArcs PCFourier
open scoped Classical

namespace PCSphere

def Q_cut (X : ℕ) : ℕ :=
  Nat.floor ((X : ℝ) ^ ((244 / 1000 : ℝ)))

def Z_cut (b h : ℕ) : ℕ :=
  b ^ Nat.ceil ((985 : ℝ) * (h : ℝ) / 1000)

def h_low (h : ℕ) : ℕ :=
  (98 * h) / 100

def Y_cut (b h : ℕ) : ℕ :=
  b ^ h_low h

def ramR (q : ℕ) (n : ℤ) : ℝ :=
  ∑ d ∈ q.divisors, if (d : ℤ) ∣ n then ((moebius (q / d) : ℤ) : ℝ) * (d : ℝ) else 0

def LambdaQR (Q x : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((moebius q : ℤ) : ℝ) / (q.totient : ℝ) * ramR q (x : ℤ)

def P0 (b h x : ℕ) : ℝ :=
  if Z_cut b h ≤ x ∧ x < b ^ h then P_wt x else 0

def M0 (b h x : ℕ) : ℝ :=
  if Z_cut b h ≤ x ∧ x < b ^ h then LambdaQR (Q_cut (b ^ h)) x else 0

def f0 (b h x : ℕ) : ℝ :=
  P0 b h x - M0 b h x

def omega_wt (b h x : ℕ) : ℝ :=
  if Z_cut b h ≤ x ∧ x < b ^ h then
    Real.log ((b ^ h : ℕ) : ℝ) / Real.log (x : ℝ)
  else 0

def P0_w (b h x : ℕ) : ℝ :=
  omega_wt b h x * P0 b h x

def M0_w (b h x : ℕ) : ℝ :=
  omega_wt b h x * M0 b h x

def f0_w (b h x : ℕ) : ℝ :=
  P0_w b h x - M0_w b h x

theorem f0_w_eq_mul (b h x : ℕ) : f0_w b h x = omega_wt b h x * f0 b h x := by
  unfold f0_w P0_w M0_w f0
  ring

theorem ram_units_eq_range {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    ∑ u ∈ (Icc 1 q).filter (fun u => u.Coprime q), ee ((u : ℝ) * (n : ℝ) / (q : ℝ)) =
    ∑ u ∈ range q, if u.Coprime q then ee ((n : ℝ) / (q : ℝ) * (u : ℝ)) else 0 := by
  rw [← sum_filter]
  by_cases hq1 : q = 1
  · subst q
    have h1 : (Icc 1 1).filter (fun u : ℕ => u.Coprime 1) = {1} := by decide
    have h2 : (range 1).filter (fun u : ℕ => u.Coprime 1) = {0} := by decide
    rw [h1, h2, sum_singleton, sum_singleton]
    push_cast
    simp only [one_mul, div_one, mul_zero, ee_int, ee_zero]
  · have hnot_q : ¬ q.Coprime q := by
      rw [Nat.coprime_self]
      omega
    have hnot_0 : ¬ (0 : ℕ).Coprime q := by
      rw [Nat.coprime_zero_left]
      omega
    have heq_set : (Icc 1 q).filter (fun u => u.Coprime q) =
        (range q).filter (fun u => u.Coprime q) := by
      ext u
      simp only [mem_filter, mem_Icc, mem_range]
      constructor
      · rintro ⟨⟨h1, h2⟩, hc⟩
        refine ⟨lt_of_le_of_ne h2 ?_, hc⟩
        rintro rfl
        exact hnot_q hc
      · rintro ⟨hlt, hc⟩
        refine ⟨⟨?_, le_of_lt hlt⟩, hc⟩
        by_contra hu0
        have : u = 0 := by omega
        subst u
        exact hnot_0 hc
    rw [heq_set]
    refine sum_congr rfl fun u _ => ?_
    congr 1
    ring

theorem ram_eq_ramR {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    ∑ u ∈ (Icc 1 q).filter (fun u => u.Coprime q), ee ((u : ℝ) * (n : ℝ) / (q : ℝ)) =
      ((ramR q n : ℝ) : ℂ) := by
  rw [ram_units_eq_range hq n]
  have hstep : ∀ u ∈ range q,
      (if u.Coprime q then ee ((n : ℝ) / (q : ℝ) * (u : ℝ)) else 0) =
      ∑ t ∈ q.divisors, if t ∣ u then ((moebius t : ℤ) : ℂ) * ee ((n : ℝ) / (q : ℝ) * (u : ℝ)) else 0 := by
    intro u _
    have hc := PCDist.cop_mu (by omega : 0 < q) u
    have hm := congrArg (· * ee ((n : ℝ) / (q : ℝ) * (u : ℝ))) hc
    simpa only [ite_mul, one_mul, zero_mul, sum_mul] using hm
  rw [sum_congr rfl hstep, sum_comm]
  have hinner : ∀ t ∈ q.divisors,
      (∑ u ∈ range q, if t ∣ u then ((moebius t : ℤ) : ℂ) * ee ((n : ℝ) / (q : ℝ) * (u : ℝ)) else 0) =
      if ((q / t : ℕ) : ℤ) ∣ n then ((moebius t : ℤ) : ℂ) * ((q / t : ℕ) : ℂ) else 0 := by
    intro t ht
    have htd : t ∣ q := Nat.dvd_of_mem_divisors ht
    have ht_pos : 0 < t := Nat.pos_of_mem_divisors ht
    let d := q / t
    have htd_eq : t * d = q := Nat.mul_div_cancel' htd
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) htd) ht_pos
    rw [← sum_filter]
    have hbij : (range q).filter (fun u => t ∣ u) = (range d).image (fun k => t * k) := by
      ext u
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hu, k, rfl⟩
        exact ⟨k, Nat.lt_of_mul_lt_mul_left (htd_eq.symm ▸ hu : t * k < t * d), rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨htd_eq ▸ Nat.mul_lt_mul_of_pos_left hk ht_pos, dvd_mul_right t k⟩
    have hinj : Set.InjOn (fun k : ℕ => t * k) ((range d : Finset ℕ) : Set ℕ) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ht_pos h
    rw [hbij, sum_image hinj, ← mul_sum]
    have hphase : ∀ k ∈ range d, ee ((n : ℝ) / (q : ℝ) * ((t * k : ℕ) : ℝ)) =
        ee ((n : ℝ) / (d : ℝ) * (k : ℝ)) := by
      intro k _
      congr 1
      have hq_cast : (q : ℝ) = (t : ℝ) * (d : ℝ) := by exact_mod_cast htd_eq.symm
      have ht_ne : (t : ℝ) ≠ 0 := by positivity
      rw [hq_cast]
      push_cast
      field_simp
    rw [sum_congr rfl hphase, PCDist.geom_ortho hd_pos n]
    dsimp only [d]
    split_ifs <;> ring
  rw [sum_congr rfl hinner]
  unfold ramR
  rw [Complex.ofReal_sum]
  refine sum_bij (fun t _ => q / t) ?_ ?_ ?_ ?_
  · intro t ht
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ht), by omega⟩
  · intro t₁ h₁ t₂ h₂ heq
    have d₁ := Nat.dvd_of_mem_divisors h₁
    have d₂ := Nat.dvd_of_mem_divisors h₂
    have e₁ := Nat.div_div_self d₁ (by omega)
    have e₂ := Nat.div_div_self d₂ (by omega)
    rw [← e₁, ← e₂, heq]
  · intro d hd
    refine ⟨q / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩, ?_⟩
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)
  · intro t ht
    have hrev : q / (q / t) = t := Nat.div_div_self (Nat.dvd_of_mem_divisors ht) (by omega)
    rw [hrev]
    split_ifs <;> push_cast <;> rfl

theorem model_eq_LambdaQR (Q x : ℕ) :
    PCFourier.model Q x = ((LambdaQR Q x : ℝ) : ℂ) := by
  unfold PCFourier.model LambdaQR PCFourier.coeff PCFourier.units
  push_cast
  refine sum_congr rfl fun q hq => ?_
  have hq1 := (mem_Icc.mp hq).1
  have hr := ram_eq_ramR hq1 (x : ℤ)
  push_cast at hr ⊢
  rw [hr]

theorem ramR_prime {p : ℕ} (hp : Nat.Prime p) (n : ℤ) :
    ramR p n = if (p : ℤ) ∣ n then (p : ℝ) - 1 else -1 := by
  unfold ramR
  rw [hp.divisors, sum_pair hp.one_lt.ne]
  have h1 : ((1 : ℕ) : ℤ) ∣ n := by simp
  have hp1 : p / 1 = p := Nat.div_one p
  have hpp : p / p = 1 := Nat.div_self hp.pos
  rw [ite_eq_left_iff.mpr fun h => (h h1).elim, hp1, hpp,
    moebius_apply_prime hp, moebius_apply_one]
  split_ifs <;> push_cast <;> ring

theorem ramR_mul_coprime {q₁ q₂ : ℕ} (_hq₁ : 1 ≤ q₁) (_hq₂ : 1 ≤ q₂)
    (hcop : q₁.Coprime q₂) (n : ℤ) :
    ramR (q₁ * q₂) n = ramR q₁ n * ramR q₂ n := by
  unfold ramR
  have hmul_div : (q₁ * q₂).divisors =
      (q₁.divisors ×ˢ q₂.divisors).image (fun p => p.1 * p.2) := by
    ext d
    simp only [Nat.mem_divisors, mem_image, mem_product]
    constructor
    · rintro ⟨hd, hne⟩
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd
      exact ⟨(d₁, d₂), ⟨⟨hd₁, fun h0 => hne (by simp [h0])⟩, ⟨hd₂, fun h0 => hne (by simp [h0])⟩⟩, rfl⟩
    · rintro ⟨⟨d₁, d₂⟩, ⟨⟨hd₁, hn1⟩, ⟨hd₂, hn2⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul hd₁ hd₂, mul_ne_zero hn1 hn2⟩
  have hinj_div : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
      ((q₁.divisors ×ˢ q₂.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, a₂⟩ ha ⟨c₁, c₂⟩ hc (heq : a₁ * a₂ = c₁ * c₂)
    obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha
    obtain ⟨hc₁, hc₂⟩ := mem_product.mp hc
    have h1 : a₁ = c₁ := Nat.dvd_antisymm
      ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha₁) |>.coprime_dvd_right
        (Nat.dvd_of_mem_divisors hc₂)).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ a₂))
      ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hc₁) |>.coprime_dvd_right
        (Nat.dvd_of_mem_divisors ha₂)).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right c₁ c₂))
    subst c₁
    have ha₁_pos : 0 < a₁ := Nat.pos_of_mem_divisors ha₁
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha₁_pos heq)
  rw [hmul_div, sum_image hinj_div, sum_mul_sum, ← sum_product']
  refine sum_congr rfl ?_
  rintro ⟨d₁, d₂⟩ hd
  obtain ⟨hd₁, hd₂⟩ := mem_product.mp hd
  have h1 : d₁ ∣ q₁ := Nat.dvd_of_mem_divisors hd₁
  have h2 : d₂ ∣ q₂ := Nat.dvd_of_mem_divisors hd₂
  have hc_d : IsCoprime (d₁ : ℤ) (d₂ : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (hcop.coprime_dvd_left h1 |>.coprime_dvd_right h2)
  have hdvd_iff : (((d₁ * d₂ : ℕ) : ℤ) ∣ n) ↔ ((d₁ : ℤ) ∣ n ∧ (d₂ : ℤ) ∣ n) := by
    rw [Nat.cast_mul]
    exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun ⟨ha, hb⟩ => hc_d.mul_dvd ha hb⟩
  have hdiv : (q₁ * q₂) / (d₁ * d₂) = (q₁ / d₁) * (q₂ / d₂) :=
    (Nat.div_mul_div_comm h1 h2).symm
  have hc_q : (q₁ / d₁).Coprime (q₂ / d₂) :=
    (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd h1)).coprime_dvd_right (Nat.div_dvd_of_dvd h2)
  have hmu : ((moebius ((q₁ / d₁) * (q₂ / d₂)) : ℤ) : ℝ) =
      ((moebius (q₁ / d₁) : ℤ) : ℝ) * ((moebius (q₂ / d₂) : ℤ) : ℝ) := by
    have hm := isMultiplicative_moebius.map_mul_of_coprime hc_q
    exact_mod_cast hm
  by_cases ha : (d₁ : ℤ) ∣ n <;> by_cases hb : (d₂ : ℤ) ∣ n
  · have hab : ((d₁ * d₂ : ℕ) : ℤ) ∣ n := hdvd_iff.mpr ⟨ha, hb⟩
    dsimp only
    rw [ite_eq_left_iff.mpr fun h => (h hab).elim,
      ite_eq_left_iff.mpr fun h => (h ha).elim,
      ite_eq_left_iff.mpr fun h => (h hb).elim, hdiv, hmu]
    push_cast
    ring
  · have hab : ¬ (((d₁ * d₂ : ℕ) : ℤ) ∣ n) := fun h => hb (hdvd_iff.mp h).2
    dsimp only
    rw [ite_eq_right_iff.mpr fun h => (hab h).elim, ite_eq_right_iff.mpr fun h => (hb h).elim, mul_zero]
  · have hab : ¬ (((d₁ * d₂ : ℕ) : ℤ) ∣ n) := fun h => ha (hdvd_iff.mp h).1
    dsimp only
    rw [ite_eq_right_iff.mpr fun h => (hab h).elim, ite_eq_right_iff.mpr fun h => (ha h).elim, zero_mul]
  · have hab : ¬ (((d₁ * d₂ : ℕ) : ℤ) ∣ n) := fun h => ha (hdvd_iff.mp h).1
    dsimp only
    rw [ite_eq_right_iff.mpr fun h => (hab h).elim, ite_eq_right_iff.mpr fun h => (ha h).elim, zero_mul]

theorem ramR_squarefree_eq {q : ℕ} (hsq : Squarefree q) (n : ℤ) :
    |ramR q n| = ∏ p ∈ q.primeFactors, (if (p : ℤ) ∣ n then (p : ℝ) - 1 else 1) := by
  have hq0 : q ≠ 0 := hsq.ne_zero
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  have hall_p : ∀ p ∈ q.primeFactors, Nat.Prime p :=
    fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      |ramR (∏ p ∈ S, p) n| = ∏ p ∈ S, (if (p : ℤ) ∣ n then (p : ℝ) - 1 else 1) ∧
      (∏ p ∈ S, p).primeFactors = S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp [ramR]
    | insert p S hpS ih =>
      intro hSp
      have hp := hSp p (mem_insert_self p S)
      have hS' : ∀ r ∈ S, Nat.Prime r := fun r hr => hSp r (mem_insert_of_mem hr)
      obtain ⟨ih1, ih2⟩ := ih hS'
      have hcop : p.Coprime (∏ r ∈ S, r) :=
        Nat.coprime_prod_right_iff.mpr fun r hr =>
          (Nat.coprime_primes hp (hS' r hr)).mpr fun heq => hpS (heq ▸ hr)
      have hposS : 1 ≤ ∏ r ∈ S, r := prod_pos fun r hr => (hS' r hr).pos
      rw [prod_insert hpS, ramR_mul_coprime hp.one_le hposS hcop, abs_mul, ih1,
        prod_insert hpS, ramR_prime hp]
      refine ⟨congrArg (· * _) ?_, ?_⟩
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        split_ifs
        · exact abs_of_nonneg (by linarith)
        · norm_num
      · simpa only [prod_insert hpS] using Nat.primeFactors_prod hSp
  obtain ⟨heq, hpf⟩ := hgen q.primeFactors hall_p
  rwa [hpf]

theorem totient_squarefree_eq {q : ℕ} (hsq : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  have hall_p : ∀ p ∈ q.primeFactors, Nat.Prime p :=
    fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ((∏ p ∈ S, p).totient : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert p S hpS ih =>
      intro hSp
      have hp := hSp p (mem_insert_self p S)
      have hS' : ∀ r ∈ S, Nat.Prime r := fun r hr => hSp r (mem_insert_of_mem hr)
      have hcop : p.Coprime (∏ r ∈ S, r) :=
        Nat.coprime_prod_right_iff.mpr fun r hr =>
          (Nat.coprime_primes hp (hS' r hr)).mpr fun heq => hpS (heq ▸ hr)
      rw [prod_insert hpS, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul,
        ih hS', prod_insert hpS, Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [hgen q.primeFactors hall_p, Nat.primeFactors_prod hall_p]

theorem ramR_div_totient_eq {q : ℕ} (hsq : Squarefree q) (x : ℕ) :
    |ramR q (x : ℤ)| / (q.totient : ℝ) = 1 / ((q / q.gcd x).totient : ℝ) := by
  let g := q.gcd x
  let r := q / g
  have hgd : g ∣ q := Nat.gcd_dvd_left q x
  have hgr_eq : g * r = q := Nat.mul_div_cancel' hgd
  have hsq_g : Squarefree g := hsq.squarefree_of_dvd hgd
  have hsq_r : Squarefree r := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hgd)
  have hcop_gr : g.Coprime r := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpg : p ∣ g := dvd_trans hpd (Nat.gcd_dvd_left g r)
    have hpr : p ∣ r := dvd_trans hpd (Nat.gcd_dvd_right g r)
    have hp2 : p * p ∣ q := hgr_eq ▸ mul_dvd_mul hpg hpr
    exact hp.not_isUnit (hsq p hp2)
  rw [ramR_squarefree_eq hsq (x : ℤ), totient_squarefree_eq hsq, ← prod_div_distrib,
    totient_squarefree_eq hsq_r]
  have hpf_split : q.primeFactors = g.primeFactors ∪ r.primeFactors := by
    rw [← hgr_eq]
    exact hcop_gr.primeFactors_mul
  have hpf_disj : Disjoint g.primeFactors r.primeFactors := hcop_gr.disjoint_primeFactors
  rw [hpf_split, prod_union hpf_disj]
  have hg_prod : (∏ p ∈ g.primeFactors,
      (if (p : ℤ) ∣ (x : ℤ) then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1)) = 1 := by
    refine prod_eq_one fun p hp => ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hpx : (p : ℤ) ∣ (x : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.gcd_dvd_right q x))
    have hp_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      linarith
    rw [ite_eq_left_iff.mpr fun h => (h hpx).elim, div_self hp_ne]
  have hr_prod : (∏ p ∈ r.primeFactors,
      (if (p : ℤ) ∣ (x : ℤ) then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1)) =
      1 / ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
    rw [one_div, ← prod_inv_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hpr_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hnot_px : ¬ ((p : ℤ) ∣ (x : ℤ)) := by
      intro hpx
      have hpx_nat : p ∣ x := Int.natCast_dvd_natCast.mp hpx
      have hpg : p ∣ g := Nat.dvd_gcd (dvd_trans hpr_dvd (Nat.div_dvd_of_dvd hgd)) hpx_nat
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      exact hp_pr.not_dvd_one (hcop_gr.gcd_eq_one ▸ Nat.dvd_gcd hpg hpr_dvd)
    rw [ite_eq_right_iff.mpr fun h => (hnot_px h).elim, one_div]
  rw [hg_prod, one_mul, hr_prod]

theorem totient_inv_sum_le {X Q : ℕ} (hX : 10 ≤ X) (hQX : Q ≤ X) :
    ∑ r ∈ Icc 1 Q, (1 : ℝ) / (r.totient : ℝ) ≤ 60 * (PCFourier.logs X) ^ 3 := by
  have hterm : ∀ r ∈ Icc 1 Q,
      (1 : ℝ) / (r.totient : ℝ) ≤ 30 * (PCFourier.logs X) ^ 2 * (r : ℝ)⁻¹ := by
    intro r hr
    obtain ⟨hr1, hrQ⟩ := mem_Icc.mp hr
    have hrX : r ≤ X := hrQ.trans hQX
    have h1 : (r : ℝ) / (r.totient : ℝ) ≤ 30 * Real.log ((r : ℝ) + 2) ^ 2 :=
      div_totient_le hr1
    have hlog : Real.log ((r : ℝ) + 2) ≤ PCFourier.logs X :=
      PCFourier.small_log hX (by positivity)
        (by nlinarith [show (10 : ℝ) ≤ X by exact_mod_cast hX, show (r : ℝ) ≤ X by exact_mod_cast hrX])
    have hlog_nn : 0 ≤ Real.log ((r : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have h2 : (r : ℝ) / (r.totient : ℝ) ≤ 30 * (PCFourier.logs X) ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog 2) (by norm_num))
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    calc
      (1 : ℝ) / (r.totient : ℝ) = ((r : ℝ) / (r.totient : ℝ)) * (r : ℝ)⁻¹ := by field_simp
      _ ≤ 30 * (PCFourier.logs X) ^ 2 * (r : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
  calc
    ∑ r ∈ Icc 1 Q, (1 : ℝ) / (r.totient : ℝ)
      ≤ ∑ r ∈ Icc 1 Q, 30 * (PCFourier.logs X) ^ 2 * (r : ℝ)⁻¹ := sum_le_sum hterm
    _ = 30 * (PCFourier.logs X) ^ 2 * PCDist.harm Q := by
      unfold PCDist.harm
      rw [mul_sum]
    _ ≤ 30 * (PCFourier.logs X) ^ 2 * (2 * PCFourier.logs X) := by
      have hlogs_nn : 0 ≤ PCFourier.logs X := le_trans zero_le_one (PCFourier.one_le_logs hX)
      exact mul_le_mul_of_nonneg_left (PCDist.harm_logs hX hQX) (by positivity)
    _ = 60 * (PCFourier.logs X) ^ 3 := by ring

theorem LambdaQR_bound {X Q x : ℕ} (hX : 10 ≤ X) (hQX : Q ≤ X) (hx : 1 ≤ x) :
    |LambdaQR Q x| ≤ 60 * (PCFourier.logs X) ^ 3 * (x.divisors.card : ℝ) := by
  unfold LambdaQR
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsub_sq : ∑ q ∈ Icc 1 Q, |((moebius q : ℤ) : ℝ) / (q.totient : ℝ) * ramR q (x : ℤ)| ≤
      ∑ q ∈ (Icc 1 Q).filter Squarefree, 1 / ((q / q.gcd x).totient : ℝ) := by
    rw [sum_filter]
    refine sum_le_sum fun q hq => ?_
    by_cases hsq : Squarefree q
    · rw [ite_eq_left_iff.mpr fun h => (h hsq).elim, abs_mul, abs_div]
      have hmu : |((moebius q : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := q)
      have htot_nn : 0 ≤ (q.totient : ℝ) := Nat.cast_nonneg _
      rw [abs_of_nonneg htot_nn, ← ramR_div_totient_eq hsq x, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg _) hmu) htot_nn
    · rw [ite_eq_right_iff.mpr fun h => (hsq h).elim,
        moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, zero_div, zero_mul, abs_zero]
  refine hsub_sq.trans ?_
  let S := (Icc 1 Q).filter Squarefree
  have hfib : ∑ q ∈ S, 1 / ((q / q.gcd x).totient : ℝ) ≤
      ∑ g ∈ x.divisors, ∑ r ∈ Icc 1 Q, 1 / (r.totient : ℝ) := by
    let φ_map : ℕ → ℕ × ℕ := fun q => (q.gcd x, q / q.gcd x)
    have hmaps : ∀ q ∈ S, φ_map q ∈ x.divisors ×ˢ Icc 1 Q := by
      intro q hq
      obtain ⟨hqI, _⟩ := mem_filter.mp hq
      obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hqI
      have hg_pos : 0 < q.gcd x := Nat.gcd_pos_of_pos_left x (by omega)
      refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q x, by omega⟩,
        mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left q x)) hg_pos,
          (Nat.div_le_self _ _).trans hqQ⟩⟩
    have hinj : Set.InjOn φ_map ((S : Finset ℕ) : Set ℕ) := by
      intro q₁ _ q₂ _ heq
      have h1 : (φ_map q₁).1 * (φ_map q₁).2 = q₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left q₁ x)
      have h2 : (φ_map q₂).1 * (φ_map q₂).2 = q₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left q₂ x)
      rw [← h1, ← h2, heq]
    rw [← sum_product']
    calc
      ∑ q ∈ S, 1 / ((q / q.gcd x).totient : ℝ)
        = ∑ p ∈ S.image φ_map, 1 / (p.2.totient : ℝ) :=
          (sum_image (f := fun p : ℕ × ℕ => 1 / (p.2.totient : ℝ)) hinj).symm
      _ ≤ ∑ p ∈ x.divisors ×ˢ Icc 1 Q, 1 / (p.2.totient : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
  refine hfib.trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm (x.divisors.card : ℝ)]
  exact mul_le_mul_of_nonneg_right (totient_inv_sum_le hX hQX) (Nat.cast_nonneg _)

theorem omega_wt_bounds {b h x : ℕ} (hb : 100 ≤ b) (hh : 2 ≤ h) :
    0 ≤ omega_wt b h x ∧ omega_wt b h x ≤ 2 := by
  unfold omega_wt
  split_ifs with hmem
  · obtain ⟨hZx, hxX⟩ := hmem
    let kZ := Nat.ceil ((985 : ℝ) * (h : ℝ) / 1000)
    have hkZ_ge : (h : ℝ) / 2 ≤ (kZ : ℝ) := by
      have hceil := Nat.le_ceil ((985 : ℝ) * (h : ℝ) / 1000)
      have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      linarith
    have hkZ_pos : 1 ≤ kZ := by
      have : (1 : ℝ) ≤ (kZ : ℝ) := by
        have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        linarith
      exact_mod_cast this
    have hZ_gt1 : (1 : ℝ) < (Z_cut b h : ℝ) := by
      unfold Z_cut
      change (1 : ℝ) < ((b ^ kZ : ℕ) : ℝ)
      exact_mod_cast one_lt_pow₀ (by omega : 1 < b) (by omega : kZ ≠ 0)
    have hx_gt1 : (1 : ℝ) < (x : ℝ) := lt_of_lt_of_le hZ_gt1 (by exact_mod_cast hZx)
    have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos hx_gt1
    have hX_ge1 : (1 : ℝ) ≤ ((b ^ h : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow h b (by omega)
    have hlogX_nn : 0 ≤ Real.log ((b ^ h : ℕ) : ℝ) := Real.log_nonneg hX_ge1
    refine ⟨div_nonneg hlogX_nn hlogx_pos.le, (div_le_iff₀ hlogx_pos).mpr ?_⟩
    have hlogZ_le : Real.log (Z_cut b h : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (lt_trans zero_lt_one hZ_gt1) (by exact_mod_cast hZx)
    have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
    have hlogX_eq : Real.log ((b ^ h : ℕ) : ℝ) = (h : ℝ) * Real.log (b : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hlogZ_eq : Real.log (Z_cut b h : ℝ) = (kZ : ℝ) * Real.log (b : ℝ) := by
      unfold Z_cut
      change Real.log ((b ^ kZ : ℕ) : ℝ) = _
      rw [Nat.cast_pow, Real.log_pow]
    rw [hlogX_eq]
    have hhalf : (h : ℝ) * Real.log (b : ℝ) ≤ 2 * ((kZ : ℝ) * Real.log (b : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_right hkZ_ge hlogb_nn]
    linarith
  · norm_num

theorem endpoint_exp_bound (b : ℕ) (hb : 100 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ B_ε : ℝ, 1 ≤ B_ε ∧ ∀ (h x : ℕ), 2 ≤ h →
      ∀ g : ℕ → ℝ,
        (g = P0 b h ∨ g = M0 b h ∨ g = f0 b h ∨ g = P0_w b h ∨ g = M0_w b h ∨ g = f0_w b h) →
        |g x| ≤ B_ε * Real.exp (ε * (h : ℝ)) := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * Real.log (b : ℝ)) / ε)
  have hlogb_pos : 0 < Real.log (b : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hK
    exact_mod_cast this
  obtain ⟨C_div, hC1, hdiv⟩ := PCDist.divisorPower K hK_pos
  let c_half : ℝ := ε / 2
  have hc_pos : 0 < c_half := by positivity
  let C_log : ℝ := 6 * (6 * Real.log (b : ℝ) / c_half) ^ 3
  let B_ε : ℝ := max 1 (4 * (1 + 60 * C_div) * (1 + C_log))
  have hB1 : 1 ≤ B_ε := le_max_left _ _
  refine ⟨B_ε, hB1, fun h x hh g hg => ?_⟩
  let X := b ^ h
  have hX10 : 10 ≤ X := by
    calc
      10 ≤ 100 ^ 2 := by decide
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
      _ ≤ b ^ h := Nat.pow_le_pow_right (by omega) hh
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hQX : Q_cut X ≤ X := by
    unfold Q_cut
    have hrp : (X : ℝ) ^ ((244 / 1000 : ℝ)) ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    rw [Real.rpow_one] at hrp
    exact Nat.floor_le_of_le hrp
  have hlogs_le : (PCFourier.logs X) ^ 3 ≤ C_log * Real.exp (c_half * (h : ℝ)) := by
    have hl : PCFourier.logs X ≤ 6 * (h : ℝ) * Real.log (b : ℝ) := by
      unfold PCFourier.logs
      have hcast : (X : ℝ) = (b : ℝ) ^ h := by dsimp [X]; push_cast; rfl
      rw [hcast, Real.log_pow]
      nlinarith
    have hlogs_nn : 0 ≤ PCFourier.logs X := le_trans zero_le_one (PCFourier.one_le_logs hX10)
    have hpow3 : (PCFourier.logs X) ^ 3 ≤ (6 * Real.log (b : ℝ) / c_half) ^ 3 * (c_half * (h : ℝ)) ^ 3 := by
      calc
        (PCFourier.logs X) ^ 3 ≤ (6 * (h : ℝ) * Real.log (b : ℝ)) ^ 3 :=
          pow_le_pow_left₀ hlogs_nn hl 3
        _ = (6 * Real.log (b : ℝ) / c_half) ^ 3 * (c_half * (h : ℝ)) ^ 3 := by
          field_simp
    have hexp3 := Real.pow_div_factorial_le_exp (c_half * (h : ℝ)) (by positivity) 3
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3, div_le_iff₀ (by norm_num : (0 : ℝ) < 6)] at hexp3
    dsimp only [C_log]
    calc
      (PCFourier.logs X) ^ 3 ≤ (6 * Real.log (b : ℝ) / c_half) ^ 3 * (c_half * (h : ℝ)) ^ 3 := hpow3
      _ ≤ (6 * Real.log (b : ℝ) / c_half) ^ 3 * (Real.exp (c_half * (h : ℝ)) * 6) :=
        mul_le_mul_of_nonneg_left hexp3 (by positivity)
      _ = 6 * (6 * Real.log (b : ℝ) / c_half) ^ 3 * Real.exp (c_half * (h : ℝ)) := by ring
  have hP0_le : |P0 b h x| ≤ C_log * Real.exp (ε * (h : ℝ)) := by
    unfold P0 P_wt
    split_ifs with h1 h2
    · have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast h2.pos
      have hx_le : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1.2.le
      have hlogx : Real.log (x : ℝ) ≤ PCFourier.logs X := by
        unfold PCFourier.logs
        have : Real.log (x : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hx_pos hx_le
        have hnn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
        linarith
      rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast h2.one_le))]
      have h1_logs : 1 ≤ PCFourier.logs X := PCFourier.one_le_logs hX10
      have hcub : PCFourier.logs X ≤ (PCFourier.logs X) ^ 3 := by
        nlinarith [sq_nonneg (PCFourier.logs X - 1)]
      have hexp_mono : Real.exp (c_half * (h : ℝ)) ≤ Real.exp (ε * (h : ℝ)) :=
        Real.exp_le_exp.mpr (by dsimp [c_half]; nlinarith [Nat.cast_nonneg (α := ℝ) h])
      exact (hlogx.trans (hcub.trans hlogs_le)).trans
        (mul_le_mul_of_nonneg_left hexp_mono (by dsimp [C_log]; positivity))
    · simp only [abs_zero]; dsimp [C_log]; positivity
    · simp only [abs_zero]; dsimp [C_log]; positivity
  have hM0_le : |M0 b h x| ≤ 60 * C_div * C_log * Real.exp (ε * (h : ℝ)) := by
    unfold M0
    split_ifs with h1
    · have hZ_pos : 1 ≤ Z_cut b h := Nat.one_le_pow _ b (by omega)
      have hx1 : 1 ≤ x := hZ_pos.trans h1.1
      have hL := LambdaQR_bound hX10 hQX hx1
      have hdiv_x : (x.divisors.card : ℝ) ≤ C_div * Real.exp (c_half * (h : ℝ)) := by
        apply le_of_pow_le_pow_left₀ hK_pos.ne' (by positivity)
        rw [mul_pow, ← Real.exp_nat_mul]
        have h1_div := hdiv x (by omega)
        have hx_le : (x : ℝ) ≤ ((b : ℝ) ^ h) := by
          have : x ≤ b ^ h := h1.2.le
          exact_mod_cast this
        have hbh_exp : ((b : ℝ) ^ h) ≤ Real.exp (c_half * (h : ℝ) * (K : ℝ)) := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (b : ℝ) ^ h), Real.log_pow]
          apply Real.exp_le_exp.mpr
          have hK' : 2 * Real.log (b : ℝ) ≤ (K : ℝ) * ε := ((div_lt_iff₀ hε).mp hK).le
          dsimp [c_half]
          nlinarith [Nat.cast_nonneg (α := ℝ) h]
        have hC_pow : C_div ≤ C_div ^ K := le_self_pow₀ hC1 hK_pos.ne'
        calc
          (x.divisors.card : ℝ) ^ K ≤ C_div * (x : ℝ) := h1_div
          _ ≤ C_div * ((b : ℝ) ^ h) := mul_le_mul_of_nonneg_left hx_le (by linarith)
          _ ≤ C_div ^ K * Real.exp ((K : ℝ) * (c_half * (h : ℝ))) := by
            rw [mul_comm (K : ℝ)]
            exact mul_le_mul hC_pow hbh_exp (by positivity) (by positivity)
      calc
        |LambdaQR (Q_cut X) x| ≤ 60 * (PCFourier.logs X) ^ 3 * (x.divisors.card : ℝ) := hL
        _ ≤ 60 * (C_log * Real.exp (c_half * (h : ℝ))) * (C_div * Real.exp (c_half * (h : ℝ))) := by
          have h1_nn : 0 ≤ 60 * (PCFourier.logs X) ^ 3 := by
            have := PCFourier.one_le_logs hX10
            positivity
          have h2_nn : 0 ≤ C_log * Real.exp (c_half * (h : ℝ)) := by dsimp [C_log]; positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlogs_le (by norm_num)) hdiv_x
            (Nat.cast_nonneg _) (by positivity)
        _ = 60 * C_div * C_log * Real.exp (ε * (h : ℝ)) := by
          have hsum_c : c_half * (h : ℝ) + c_half * (h : ℝ) = ε * (h : ℝ) := by dsimp [c_half]; ring
          rw [show 60 * (C_log * Real.exp (c_half * (h : ℝ))) * (C_div * Real.exp (c_half * (h : ℝ))) =
            60 * C_div * C_log * (Real.exp (c_half * (h : ℝ)) * Real.exp (c_half * (h : ℝ))) by ring,
            ← Real.exp_add, hsum_c]
    · simp only [abs_zero]
      have : 0 ≤ C_log := by dsimp [C_log]; positivity
      positivity
  have hf0_le : |f0 b h x| ≤ (1 + 60 * C_div) * C_log * Real.exp (ε * (h : ℝ)) := by
    unfold f0
    refine (abs_sub _ _).trans ?_
    calc
      |P0 b h x| + |M0 b h x|
        ≤ C_log * Real.exp (ε * (h : ℝ)) + 60 * C_div * C_log * Real.exp (ε * (h : ℝ)) := add_le_add hP0_le hM0_le
      _ = (1 + 60 * C_div) * C_log * Real.exp (ε * (h : ℝ)) := by ring
  have hom := omega_wt_bounds (x := x) hb hh
  have hom_abs : |omega_wt b h x| ≤ 2 := by
    rw [abs_of_nonneg hom.1]
    exact hom.2
  have hClog_nn : 0 ≤ C_log := by dsimp [C_log]; positivity
  have hbase_le : 2 * ((1 + 60 * C_div) * C_log) ≤ B_ε := by
    refine le_trans ?_ (le_max_right _ _)
    nlinarith
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · calc
      |P0 b h x| ≤ C_log * Real.exp (ε * (h : ℝ)) := hP0_le
      _ ≤ B_ε * Real.exp (ε * (h : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  · calc
      |M0 b h x| ≤ 60 * C_div * C_log * Real.exp (ε * (h : ℝ)) := hM0_le
      _ ≤ B_ε * Real.exp (ε * (h : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  · calc
      |f0 b h x| ≤ (1 + 60 * C_div) * C_log * Real.exp (ε * (h : ℝ)) := hf0_le
      _ ≤ B_ε * Real.exp (ε * (h : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  · unfold P0_w
    rw [abs_mul]
    calc
      |omega_wt b h x| * |P0 b h x| ≤ 2 * (C_log * Real.exp (ε * (h : ℝ))) :=
        mul_le_mul hom_abs hP0_le (abs_nonneg _) (by norm_num)
      _ ≤ B_ε * Real.exp (ε * (h : ℝ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  · unfold M0_w
    rw [abs_mul]
    calc
      |omega_wt b h x| * |M0 b h x| ≤ 2 * (60 * C_div * C_log * Real.exp (ε * (h : ℝ))) :=
        mul_le_mul hom_abs hM0_le (abs_nonneg _) (by norm_num)
      _ ≤ B_ε * Real.exp (ε * (h : ℝ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  · rw [f0_w_eq_mul, abs_mul]
    calc
      |omega_wt b h x| * |f0 b h x| ≤ 2 * ((1 + 60 * C_div) * C_log * Real.exp (ε * (h : ℝ))) :=
        mul_le_mul hom_abs hf0_le (abs_nonneg _) (by norm_num)
      _ ≤ B_ε * Real.exp (ε * (h : ℝ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hbase_le (Real.exp_pos _).le

theorem endpoint_proj_rpow_bound (b : ℕ) (hb : 100 ≤ b) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (h : ℕ), 2 ≤ h →
      ∀ g : ℕ → ℝ,
        (g = P0 b h ∨ g = M0 b h ∨ g = f0 b h ∨ g = P0_w b h ∨ g = M0_w b h ∨ g = f0_w b h) →
        (∀ x : ℕ, |g x| ≤ B₀ * (((b ^ h : ℕ) : ℝ) ^ ((1 / 50000 : ℝ)))) ∧
        ((((b ^ h : ℕ) : ℝ)⁻¹) * ∑ x ∈ range (b ^ h), |g x| ^ 2 ≤
          B₀ * (((b ^ h : ℕ) : ℝ) ^ ((1 / 50000 : ℝ)))) := by
  have hlogb_pos : 0 < Real.log (b : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  let ε : ℝ := Real.log (b : ℝ) / 100000
  obtain ⟨B₁, hB1, hbd⟩ := endpoint_exp_bound b hb (show 0 < ε by dsimp [ε]; positivity)
  refine ⟨B₁ ^ 2, one_le_pow₀ hB1, fun h hh g hg => ?_⟩
  let X := b ^ h
  have hX_pos : (0 : ℝ) < (X : ℝ) := by dsimp [X]; positivity
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.one_le_pow h b (by omega)
  have hexp_eq : Real.exp (ε * (h : ℝ)) = (X : ℝ) ^ ((1 / 100000 : ℝ)) := by
    rw [Real.rpow_def_of_pos hX_pos]
    congr 1
    dsimp [X, ε]
    rw [Nat.cast_pow, Real.log_pow]
    ring
  have hpt100 : ∀ x : ℕ, |g x| ≤ B₁ * (X : ℝ) ^ ((1 / 100000 : ℝ)) := by
    intro x
    simpa only [hexp_eq] using hbd h x hh g hg
  have hrp_le : (X : ℝ) ^ ((1 / 100000 : ℝ)) ≤ (X : ℝ) ^ ((1 / 50000 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hB_le : B₁ ≤ B₁ ^ 2 := le_self_pow₀ hB1 (by decide)
  refine ⟨fun x => ?_, ?_⟩
  · exact (hpt100 x).trans (mul_le_mul hB_le hrp_le (by positivity) (by positivity))
  · have hsq : ∀ x ∈ range X, |g x| ^ 2 ≤ B₁ ^ 2 * (X : ℝ) ^ ((1 / 50000 : ℝ)) := by
      intro x _
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpt100 x) 2
      rw [mul_pow, ← Real.rpow_mul_natCast hX_pos.le] at h1
      simpa only [show (1 / 100000 : ℝ) * (2 : ℕ) = 1 / 50000 by norm_num] using h1
    calc
      ((X : ℝ)⁻¹) * ∑ x ∈ range X, |g x| ^ 2
        ≤ ((X : ℝ)⁻¹) * ∑ _x ∈ range X, (B₁ ^ 2 * (X : ℝ) ^ ((1 / 50000 : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hsq) (by positivity)
      _ = B₁ ^ 2 * (X : ℝ) ^ ((1 / 50000 : ℝ)) := by
          rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hX_pos.ne', one_mul]

end PCSphere
end
end SphMS
