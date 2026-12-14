import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOrig
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriEdgeBox
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriPrime
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriEdge

/- TriDeltaPoint -/
section

/-! Removing the mean at the prime modulus leaves one sparse progression
and two errors from the totients. -/

namespace Tri.Delta
noncomputable section

def residual (x q s n m : ℕ) : ℂ :=
  delta x (q*s) n m - row (2*x) q s n m - delta x q n m / (s:ℂ)

def charge (x q s z : ℕ) : ℝ :=
  (if s ∣ z ∧ Nat.ModEq q z (2*x) then 1/(s:ℝ) else 0) +
  ((if s ∣ z then 1 / ((q.totient:ℝ)*s) else 0) +
    2 / ((q.totient:ℝ)*s^2))

theorem charge_nonneg (x q s z : ℕ) : 0 ≤ charge x q s z := by
  unfold charge
  positivity

private theorem of_hit {A q n m : ℕ} (hq : q.Coprime A) (he : Nat.ModEq q (m*n) A) :
    n.Coprime q := by
  have hmn : (m*n).Coprime q := he.gcd_eq.trans hq.symm
  exact (Nat.coprime_mul_iff_left.mp hmn).2

private theorem hit_bound {A q s : ℕ} (hq : q.Coprime A) (hs : s.Prime)
    (hsa : s.Coprime A) (n m : ℕ) :
    ‖hit A (q*s) n m - row A q s n m - hit A q n m / (s:ℂ)‖ ≤
      if s ∣ m*n ∧ Nat.ModEq q (m*n) A then 1/(s:ℝ) else 0 := by
  by_cases h : n.Coprime (q*s)
  · rw [row, ite_eq_left h, sub_sub_cancel, sub_self, norm_zero]
    positivity
  have hqs : ¬ Nat.ModEq (q*s) (m*n) A := fun he => h (of_hit (hq.mul_left hsa) he)
  rw [row, ite_eq_right h, hit, ite_eq_right hqs, sub_zero, zero_sub, norm_neg, hit]
  by_cases he : Nat.ModEq q (m*n) A
  · have hsn : s ∣ n := by
      by_contra hn
      exact h (Nat.coprime_mul_iff_right.mpr
        ⟨of_hit hq he, (hs.coprime_iff_not_dvd.mpr hn).symm⟩)
    rw [ite_eq_left he,ite_eq_left (And.intro (dvd_mul_of_dvd_right hsn m) he),norm_div,norm_one,
      Complex.norm_natCast]
  · rw [ite_eq_right he,ite_eq_right (fun h => he h.2),zero_div,norm_zero]

private theorem phi_discrepancy {q s : ℕ} (hq : 0 < q) (hs : s.Prime)
    (hqs : q.Coprime s) :
    ‖1 / (q.totient:ℂ) / (s:ℂ) - 1 / ((q*s).totient:ℂ)‖ ≤
      2 / ((q.totient:ℝ)*s^2) := by
  have hφ := Nat.totient_pos.mpr hq
  have hss : 2 ≤ s := hs.two_le
  have hp : (0:ℝ) < q.totient := Nat.cast_pos.mpr hφ
  have hs2 : (2:ℝ) ≤ s := by exact_mod_cast hss
  have hs1 : (0:ℝ) < s-1 := by linarith
  have hs0 : (0:ℝ) < s := by linarith
  have h₁ : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hφ.ne'
  have h₂ : (s:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne_zero
  have h₃ : (s:ℂ)-1 ≠ 0 := by
    rw [← Nat.cast_one (R:=ℂ), ← Nat.cast_sub hs.one_le]
    exact Nat.cast_ne_zero.mpr (by omega)
  have he :
      1 / (q.totient:ℂ) / (s:ℂ) - 1 / ((q*s).totient:ℂ) =
        -(1 / ((q.totient:ℂ)*s*((s-1:ℕ):ℂ))) := by
    rw [Nat.totient_mul hqs, Nat.totient_prime hs, Nat.cast_mul, Nat.cast_sub hs.one_le,
      Nat.cast_one]
    field_simp
    ring
  rw [he,norm_neg,norm_div,norm_one,norm_mul,norm_mul,Complex.norm_natCast,
    Complex.norm_natCast,Complex.norm_natCast,Nat.cast_sub hs.one_le,Nat.cast_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left
    (show (s:ℝ)^2 ≤ 2*s*(s-1) by nlinarith) hp.le
  linarith only [h]

private theorem phi_bound {q s : ℕ} (hq : 0 < q) (hs : s.Prime) (hqs : q.Coprime s) (z : ℕ) :
    ‖(if z.Coprime q then 1 / (q.totient:ℂ) else 0) / (s:ℂ) -
      (if z.Coprime (q*s) then 1 / ((q*s).totient:ℂ) else 0)‖ ≤
      (if s ∣ z then 1 / ((q.totient:ℝ)*s) else 0) + 2 / ((q.totient:ℝ)*s^2) := by
  simp only [Nat.coprime_mul_iff_right]
  by_cases hz : z.Coprime q
  · rw [ite_eq_left hz]
    by_cases hd : s ∣ z
    · have hnc : ¬ (z.Coprime q ∧ z.Coprime s) :=
        fun h => hs.coprime_iff_not_dvd.mp h.2.symm hd
      rw [ite_eq_left hd, ite_eq_right hnc, sub_zero,div_div,
        norm_div,norm_one,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right hd,zero_add,ite_eq_left
        (And.intro hz (hs.coprime_iff_not_dvd.mpr hd).symm)]
      exact phi_discrepancy hq hs hqs
  · rw [ite_eq_right hz,ite_eq_right (fun h => hz h.1),zero_div,sub_zero,norm_zero]
    positivity

theorem residual_le {x q s : ℕ} (hq : 0 < q) (hqx : q.Coprime (2*x))
    (hs : s.Prime) (hsx : s.Coprime (2*x)) (hqs : q.Coprime s) (n m : ℕ) :
    ‖residual x q s n m‖ ≤ charge x q s (m*n) := by
  have he : residual x q s n m =
      (hit (2*x) (q*s) n m - row (2*x) q s n m - hit (2*x) q n m / (s:ℂ)) +
      ((if (m*n).Coprime q then 1/(q.totient:ℂ) else 0) / (s:ℂ) -
       (if (m*n).Coprime (q*s) then 1/((q*s).totient:ℂ) else 0)) := by
    unfold residual delta
    ring
  rw [he]
  exact (norm_add_le _ _).trans
    (add_le_add (hit_bound hqx hs hsx n m) (phi_bound hq hs hqs (m*n)))

end
end Tri.Delta

end

/- TriDeltaCharge -/
section

/-! Count the multiples of the prime in the progression and add the
totient corrections. -/

namespace Tri.Delta
open Finset

private theorem multiple_count (x s : ℕ) :
    (((Icc 1 (2*x)).filter fun z => s ∣ z).card : ℝ) ≤ 2*(x:ℝ)/s := by
  have hi : Icc 1 (2*x) = Ioc 0 (2*x) := by
    ext
    rw [mem_Icc,mem_Ioc]
    omega
  rw [hi,Nat.Ioc_filter_dvd_card_eq_div]
  simpa using (Nat.cast_div_le (m:=2*x) (n:=s) (α:=ℝ))

private theorem progression_count {x q s : ℕ} (hq : 0 < q) (hqx : q.Coprime (2*x)) :
    (((Icc 1 (2*x)).filter fun z => s ∣ z ∧ Nat.ModEq q z (2*x)).card : ℝ)
       ≤ 2*(x:ℝ)/s/q + 1 := by
  have hcard :
      ((Icc 1 (2*x)).filter fun z => s ∣ z ∧ Nat.ModEq q z (2*x)).card ≤
      ((Icc 0 (2*x/s)).filter fun m => Nat.ModEq q (m*s) (2*x)).card := by
    refine card_le_card_of_injOn (fun z => z / s) ?_ ?_
    · intro z hz
      obtain ⟨hi,hd,he⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.zero_le _,Nat.div_le_div_right (mem_Icc.mp hi).2⟩,
        by rwa [Nat.div_mul_cancel hd]⟩
    · intro z hz w hw (he : z / s = w / s)
      rw [← Nat.div_mul_cancel (mem_filter.mp hz).2.1, he,
        Nat.div_mul_cancel (mem_filter.mp hw).2.1]
  refine (Nat.cast_le.mpr hcard).trans ?_
  refine (count_mod (n:=s) hq hqx (Nat.zero_le (2*x/s))).trans ?_
  rw [Nat.cast_zero, sub_zero]
  gcongr
  simpa using (Nat.cast_div_le (m:=2*x) (n:=s) (α:=ℝ))

private theorem charge_calc {x q s Q D l v A B : ℝ}
    (hx : 0 ≤ x) (hQ : 0 < Q) (hD : 0 < D) (hv : 0 < v) (hl : 1 ≤ l)
    (hQx : Q*D ≤ x) (hq : Q ≤ q) (hs : D ≤ s) (hvq : q ≤ l*v)
    (hA : A ≤ 2*x/s/q+1) (hB : B ≤ 2*x/s) :
    A * (1/s) + (B * (1/(v*s)) + 2*x * (2/(v*s^2))) ≤
      9*x*l/(Q*D^2) := by
  have h1 : 1 ≤ x / (Q*D) := (one_le_div (by positivity)).mpr hQx
  have hA' : A ≤ 3*x/(Q*D) := by
    calc
      _ ≤ 2*x/s/q + 1 := hA
      _ ≤ 2*x/D/Q + x/(Q*D) := by gcongr
      _ = _ := by ring
  have hB' : B ≤ 2*x/D := hB.trans (by gcongr)
  have hs0 := hD.trans_le hs
  have h₁ : 1/(v*s) ≤ l/(Q*D) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_assoc]
    gcongr
    exact hq.trans hvq
  have h₂ : 2/(v*s^2) ≤ 2*l/(Q*D^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc (2:ℝ) l,
      ← mul_assoc l]
    gcongr
    exact hq.trans hvq
  calc
    _ ≤ 3*x/(Q*D)*(1/D) + (2*x/D*(l/(Q*D)) + 2*x*(2*l/(Q*D^2))) := by
      gcongr
    _ = 3*x/(Q*D^2) + 6*x*l/(Q*D^2) := by ring
    _ ≤ 3*x*l/(Q*D^2) + 6*x*l/(Q*D^2) := add_le_add_left
      (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hl) (by positivity)) _
    _ = _ := by ring

theorem charge_sum {x Q D q s : ℕ} (hQ : 0 < Q) (hD : 0 < D)
    (hQx : (Q:ℝ)*D ≤ x) (hl : 1 ≤ L x) (hq : Q ≤ q) (hs : D ≤ s)
    (hqx : q.Coprime (2*x)) (hvq : (q:ℝ) ≤ L x * q.totient) :
    (∑ z ∈ Icc 1 (2*x), charge x q s z) ≤ 9*(x:ℝ)*L x/(Q*D^2) := by
  have hq' := hQ.trans_le hq
  have hv := Nat.totient_pos.mpr hq'
  unfold charge
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat]
  exact charge_calc (Nat.cast_nonneg _) (Nat.cast_pos.mpr hQ) (Nat.cast_pos.mpr hD)
    (Nat.cast_pos.mpr hv) hl hQx (Nat.cast_le.mpr hq) (Nat.cast_le.mpr hs) hvq
    (progression_count hq' hqx) (multiple_count x s)

end Tri.Delta

end

/- TriDeltaGroup -/
section

/-! Group the bilinear variables by product. The injection into the divisors
adapts the authors' argument for the single product in TriDiag.exact_card. -/

namespace Tri
open Finset Filter

private theorem product_fiber_card {t : ℕ} (ht : 0 < t) (P : Finset (ℕ × ℕ)) :
    (P.filter fun w => w.2*w.1 = t).card ≤ t.divisors.card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro w hw
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hw).2 ▸ dvd_mul_left _ _, ht.ne'⟩
  · rintro ⟨n,m⟩ h ⟨n',m'⟩ h' (e : n = n')
    subst n'
    have hm : m*n = t := (mem_filter.mp h).2
    have hm' : m'*n = t := (mem_filter.mp h').2
    have hn : 0 < n := Nat.pos_of_dvd_of_pos (hm ▸ dvd_mul_left n m) ht
    exact Prod.ext rfl (Nat.mul_right_cancel hn (hm.trans hm'.symm))

theorem product_group {P : Finset (ℕ × ℕ)} {S : Finset ℕ} {H : ℝ}
    (hm : ∀ w ∈ P, w.2 * w.1 ∈ S)
    (hτ : ∀ t ∈ S, 0 < t ∧ (t.divisors.card:ℝ) ≤ H)
    (f : ℕ → ℝ) (hf : ∀ t ∈ S, 0 ≤ f t) :
    (∑ w ∈ P, f (w.2 * w.1)) ≤ H * ∑ t ∈ S, f t := by
  rw [← sum_fiberwise_of_maps_to (g := fun w : ℕ × ℕ => w.2*w.1) hm, mul_sum]
  refine sum_le_sum fun t ht => ?_
  have h := hτ t ht
  calc
    _ = ∑ _w ∈ P.filter (fun w => w.2*w.1 = t), f t :=
      sum_congr rfl fun w hw => congrArg f (mem_filter.mp hw).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (product_fiber_card h.1 P)).trans h.2) (hf t ht)

theorem tau_twice : ∀ᶠ x : ℕ in atTop,
    ∀ t ∈ Icc 1 (2*x), 0 < t ∧ (t.divisors.card:ℝ) ≤ L x := by
  filter_upwards [tau_ten,eventually_ge_atTop 2] with x h hx t ht
  obtain ⟨ht,hb⟩ := mem_Icc.mp ht
  refine ⟨ht, h t ht ?_⟩
  have h2 : 2*x ≤ x^2 := by nlinarith
  exact_mod_cast hb.trans (h2.trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 10)))

theorem region_majorant {x D Q U y : ℕ} {b c : ℕ → ℝ}
    (h : Scale x D Q U) (hw : Window x y) (hb : SmallCoeffs x b) (hc : SmallCoeffs x c)
    (hτ : ∀ t ∈ Icc 1 (2*x), 0 < t ∧ (t.divisors.card:ℝ) ≤ L x)
    (g : ℕ → ℕ → ℂ) (f : ℕ → ℝ) (hf : ∀ t ∈ Icc 1 (2*x), 0 ≤ f t)
    (hg : ∀ n m, ‖g n m‖ ≤ f (m*n)) :
    ‖region x y U b c g‖ ≤ (L x)^3 * ∑ t ∈ Icc 1 (2*x), f t := by
  let P := (Ico U (2*U) ×ˢ Icc 1 (2*x)).filter (fun w => x ≤ w.2*w.1 ∧ w.2*w.1 < y)
  have hm (w : ℕ × ℕ) (hw' : w ∈ P) : w.2*w.1 ∈ Icc 1 (2*x) := by
    have hr := (mem_filter.mp hw').2
    have := hw.hi
    have := h.hx
    exact mem_Icc.mpr (by omega)
  have he : region x y U b c g =
      ∑ w ∈ P, (b w.1:ℂ) * (c w.2:ℂ) * g w.1 w.2 := by
    unfold P
    rw [sum_filter, sum_product]
    rfl
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ w ∈ P, (L x)^2 * f (w.2*w.1) := by
      refine sum_le_sum fun w hw' => ?_
      have hwm := mem_Icc.mp (hm w hw')
      obtain ⟨hn,hm'⟩ := mem_product.mp (mem_filter.mp hw').1
      have hnb : w.1 ∈ Icc 1 (2*x) := mem_Icc.mpr
        ⟨h.hu.trans_le (mem_Ico.mp hn).1, (Nat.le_of_dvd hwm.1 (dvd_mul_left _ _)).trans hwm.2⟩
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,sq]
      have hL := (abs_nonneg _).trans (hb.bound _ hnb)
      exact mul_le_mul (mul_le_mul (hb.bound _ hnb) (hc.bound _ hm') (abs_nonneg _) hL)
        (hg _ _) (norm_nonneg _) (mul_nonneg hL hL)
    _ ≤ _ := by
      rw [← mul_sum,show L x ^ 3 = L x ^ 2 * L x by ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left (product_group hm hτ f hf) (sq_nonneg _)

end Tri

end

/- TriDelta -/
section

/-! The discrepancy on a product modulus consists of the row, the original
discrepancy divided by the prime, and an error supported mainly on multiples
of the prime. -/

namespace Tri
open Finset Filter

private theorem delta_region (x y U q s : ℕ) (b c : ℕ → ℝ) :
    region x y U b c (delta x (q*s)) - region x y U b c (row (2*x) q s) =
      region x y U b c (Delta.residual x q s) + region x y U b c (delta x q) / (s:ℂ) := by
  unfold region
  simp only [sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  unfold Delta.residual
  split
  · ring
  · simp

private theorem delta_calc {x Q D s l : ℝ} (hx : 0 < x) (hQ : 0 < Q) (hD : 0 < D)
    (hs : D ≤ s) (hl : 10 ≤ l) (hd : l^44 ≤ D) :
    l^3 * (9*x*l/(Q*D^2)) + x/(Q*l^40)/s ≤ x/(Q*D*l^35) := by
  have hl' : 1 ≤ l := by linarith
  have hp : 0 < l := by linarith
  have h5 : 10 ≤ l ^ 5 := hl.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hl' (by decide : 1 ≤ (5 : ℕ)))
  have h1 : l ^ 3 * (9*x*l/(Q*D^2)) ≤ 9*x/(Q*l^40)/D := by
    calc
      _ = 9*x/(Q*l^40)/D * (l^44/D) := by field_simp
      _ ≤ 9*x/(Q*l^40)/D * 1 := by
        exact mul_le_mul_of_nonneg_left ((div_le_one hD).mpr hd) (by positivity)
      _ = _ := mul_one _
  calc
    _ ≤ 9*x/(Q*l^40)/D + x/(Q*l^40)/D := add_le_add h1 (by gcongr)
    _ = 10*x/(Q*l^40)/D := by ring
    _ ≤ l^5*x/(Q*l^40)/D := by gcongr
    _ = _ := by field_simp

theorem diff_at : ∀ᶠ x : ℕ in atTop, ∀ {D Q U y : ℕ} {b c : ℕ → ℝ},
    Scale x D Q U → Window x y → SmallCoeffs x b → SmallCoeffs x c →
    LowAt x Q U y b c → DiffAt x D Q U y b c := by
  filter_upwards [tau_twice,tot_small_two,l_big 10] with x hτ hφ hl
  intro D Q U y b c h hw hb hc hLow q hq s hs hqs
  have hsmall := hLow q hq
  obtain ⟨hqI,hqx⟩ := mem_filter.mp hq
  obtain ⟨hsI,hsp,hsx⟩ := mem_filter.mp hs
  obtain ⟨hqlo,hqhi⟩ := mem_Ico.mp hqI
  have hslo := (mem_Ico.mp hsI).1
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (by have := h.hx; omega : 1 ≤ x)
  have hQx : (Q:ℝ)*D ≤ x := by
    rw [mul_comm]
    exact h.qhi.trans (by simpa using
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.547:ℝ) ≤ 1))
  have hqx' : q ≤ 2*x := by
    have hQQ : Q*D ≤ x := by exact_mod_cast hQx
    have hQ := (Nat.le_mul_of_pos_right Q h.hd).trans hQQ
    omega
  have hd : L x ^ 44 ≤ D := by
    rw [l_pow]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans h.dlo
  have h1 : 1 ≤ L x := by linarith
  have hqp := h.hq.trans_le hqlo
  have herr := region_majorant h hw hb hc hτ (Delta.residual x q s)
    (Delta.charge x q s) (fun z _ => Delta.charge_nonneg x q s z)
    (Delta.residual_le hqp hqx hsp hsx hqs)
  have hcharge := Delta.charge_sum h.hq h.hd hQx h1 hqlo hslo hqx (hφ q hqp hqx')
  rw [delta_region]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,Complex.norm_natCast]
  refine le_trans ?_ (delta_calc h.x_pos h.q_pos h.d_pos (Nat.cast_le.mpr hslo) hl hd)
  exact add_le_add (herr.trans (mul_le_mul_of_nonneg_left hcharge
    (pow_nonneg (zero_le_one.trans h1) _))) (div_le_div_of_nonneg_right hsmall (Nat.cast_nonneg _))

end Tri

end
