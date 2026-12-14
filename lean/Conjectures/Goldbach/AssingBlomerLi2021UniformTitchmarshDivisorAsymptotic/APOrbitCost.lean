import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitMobius
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeanSumCount

/-! An absolute majorant for the original sum and its complete-period average. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold Filter

variable {x M N Q c n m g e f d s : ℕ} {a Δ : ℤ}


namespace Frame


open MeanSum
variable {q w b k : ℕ} {S r : ℝ}

theorem Pad.qm (p : Pad x M N Q c b a) : Q ≤ M := by
  have h : 1 ≤ (x:ℝ) := by exact_mod_cast (by have := p.box.hx;omega : 1 ≤ x)
  have hp := zero_lt_one.trans_le h
  have hl := p.lone
  have : (Q:ℝ)*N ≤ M*N := by
    refine le_trans ?_ p.box.lo
    refine (mul_le_mul p.near.2 p.box.nhi (by positivity) (by positivity)).trans ?_
    rw [le_div_iff₀ (by positivity),Real.sqrt_eq_rpow, l_pow,l_pow,
      ← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le h ?_) (Real.rpow_one _).le
    norm_num
  have hpN : 0 < (N:ℝ) := by exact_mod_cast p.box.hn
  exact Nat.cast_le.mp (le_of_mul_le_mul_right this hpN)

theorem Pad.asq (p : Pad x M N Q c b a) : a.natAbs ≤ x^2 := by
  have h : 1 ≤ (x:ℝ) := by exact_mod_cast (by have := p.box.hx;omega : 1 ≤ x)
  have h₀ : L x ^ 50 ≤ x := by
    rw [l_pow]
    exact (Real.rpow_le_rpow_of_exponent_le h
       (by norm_num : 0.0000000001 * ((50:ℕ):ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  exact_mod_cast p.basic.hab.trans
    ((mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _)).trans_eq (sq _).symm)

theorem hit_pos (a : ℤ) (q l : ℕ) : 0 ≤ hit a q l := by unfold hit;split <;> simp

private theorem nonzero (p : Pad x M N Q c b a) (hm : Short N c a m) (l : ℕ) :
    ((l*m:ℕ):ℤ) - a ≠ 0 := by
  intro h
  have he := congrArg Int.natAbs (sub_eq_zero.mp h)
  rw [Int.natAbs_natCast] at he
  have hdiv : m ∣ a.natAbs := he ▸ dvd_mul_left _ _
  have ht := hm.unitA.gcd_eq_one
  rw [Nat.gcd_eq_left hdiv] at ht
  have := p.nlarge hm
  omega

private theorem div_row (p : Pad x M N Q c b a) (hm : Short N c a m) {l : ℕ}
    (hl : l ≤ 4*M) :
    (∑ w ∈ Icc Q (2*Q), hit a w (l*m)) ≤ L x := by
  let z := ((l*m:ℕ):ℤ) - a
  have hz : z.natAbs ≤ x^10 := by
    have hx := p.box.hx
    have ht : l*m ≤ 4*x := by
      exact (Nat.mul_le_mul hl hm.hi).trans
        (by rw [mul_assoc];exact Nat.mul_le_mul_left _ p.box.hi)
    have hs : z.natAbs ≤ 4*x + x^2 := by
      simpa only [Int.natAbs_natCast] using
        (Int.natAbs_sub_le ((l*m:ℕ):ℤ) a).trans
          (Nat.add_le_add (show Int.natAbs ((l*m:ℕ):ℤ) ≤ 4*x by simpa) p.asq)
    apply hs.trans
    have : 3*x^2 ≤ x^2*x^8 := by
      rw [mul_comm 3]
      exact Nat.mul_le_mul_left _ (le_trans (by decide : 3 ≤ 2^8) (Nat.pow_le_pow_left hx 8))
    rw [← pow_add] at this
    exact le_trans (by nlinarith) this
  have hsub : ((Icc Q (2*Q)).filter fun w : ℕ => (w:ℤ) ∣ z) ⊆ z.natAbs.divisors := by
    intro w hw
    exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (mem_filter.mp hw).2,
      Int.natAbs_ne_zero.mpr (nonzero p hm l)⟩
  unfold hit
  rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (p.tau _ hz)

private theorem row_count (p : Pad x M N Q c b a) (hq : q ∈ Icc Q (2*Q)) (hn : n.Coprime q) :
    (∑ l ∈ Icc 1 (4*M), hit a q (l*n)) ≤ 6*(M:ℝ)/Q := by
  obtain ⟨hq',hq''⟩ := mem_Icc.mp hq
  have hp := p.qpos
  have : NeZero q := ⟨(hp.trans_le hq').ne'⟩
  let z := (a:ZMod q)*(n:ZMod q)⁻¹
  have he (l : ℕ) : hit a q (l*n) * q =
      if (q:ℤ) ∣ (z.val:ℤ) - l then (q:ℝ) else 0 := by
    have hz : (q:ℤ) ∣ (z.val:ℤ) - l ↔ (l:ZMod q) = z := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,Int.cast_natCast,Int.cast_natCast,
        ZMod.natCast_zmod_val,eq_comm]
    simp only [hit, Mean.hit_residue a hn, hz, z, ite_mul,one_mul,zero_mul]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq')
    (sum_nonneg fun _ _ => hit_pos _ _ _)) ?_
  rw [sum_mul]
  simp_rw [he]
  refine (residue_sum (Subset.refl _) _ _).trans ?_
  have hu : q ≤ 2*M := hq''.trans (Nat.mul_le_mul_left _ p.qm)
  exact_mod_cast (by omega : 4*M + q ≤ 6*M)
private def gross (M Q : ℕ) (T : ℝ) (a : ℤ) (n m q w : ℕ) : ℝ :=
  (∑ l ∈ Icc 1 (4*M), hit a q (l*n) * hit a w (l*m)) +
    M*T/(Q:ℝ)^2 * ∑ e ∈ (q.gcd w).divisors with 0 < e, (e:ℝ)

private theorem gross_pos {T : ℝ} (ht : 0 ≤ T) : 0 ≤ gross M Q T a n m q w := by
  unfold gross
  exact add_nonneg (sum_nonneg fun _ _ => mul_nonneg (hit_pos _ _ _) (hit_pos _ _ _))
    (by positivity)

private theorem mean_le {T : ℝ} (ha : (q.gcd w).Coprime a.natAbs)
    (hQ : 0 < Q) (hq : Q ≤ q) (hw : Q ≤ w) (hn : n.Coprime q) (hm : m.Coprime w)
    (ht : ‖majorHat 0‖ ≤ T) :
    ‖(M:ℂ) * majorHat 0 *
      (((∑ l ∈ range (q.lcm w), hit a q (l*n) * hit a w (l*m))/(q.lcm w:ℝ):ℝ):ℂ)‖ ≤
    M*T/(Q:ℝ)^2 * ∑ e ∈ (q.gcd w).divisors with 0 < e, (e:ℝ) := by
  have hp := hQ.trans_le hq
  have hp' := hQ.trans_le hw
  have hl := Nat.lcm_pos hp hp'
  have hd := Nat.gcd_pos_of_pos_left w hp
  have ht' := (norm_nonneg _).trans ht
  have hsum : ((q.gcd w):ℝ) ≤ ∑ e ∈ (q.gcd w).divisors with 0 < e, (e:ℝ) :=
    single_le_sum (f := fun e : ℕ => (e:ℝ)) (fun _ _ => by positivity)
      (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hd.ne'⟩,hd⟩)
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    Mean.hit_sum hp hp' ha hn hm,abs_div,abs_of_pos (by positivity : 0 < (q.lcm w:ℝ))]
  calc
    _ ≤ (M:ℝ) * T * (1 / (q.lcm w:ℝ)) := by
      gcongr
      split <;> norm_num
    _ ≤ M*T/(Q:ℝ)^2 * (q.gcd w:ℝ) := by
      rw [mul_one_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
        mul_assoc ((M:ℝ)*T),← Nat.cast_mul,Nat.gcd_mul_lcm,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (by rw [sq]; gcongr) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

private theorem weighted_le {T : ℝ} (ha : (q.gcd w).Coprime a.natAbs)
    (hQ : 0 < Q) (hq : Q ≤ q) (hw : Q ≤ w) (hn : n.Coprime q) (hm : m.Coprime w)
    (ht : ‖majorHat 0‖ ≤ T) :
    ‖weighted M Q S r a n m q w‖ ≤ gross M Q T a n m q w := by
  have hc : ‖band Q S r q * band Q S r w‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cut_norm _ _ _)).trans (cut_norm _ _ _)
  rw [weighted,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
  rw [cross,center,show ⌊4*(M:ℝ)⌋₊ = 4*M by norm_cast;rw [Nat.floor_natCast]]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (mean_le ha hQ hq hw hn hm ht))
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (hit_pos _ _ _) (hit_pos _ _ _))]
  refine mul_le_of_le_one_left (mul_nonneg (hit_pos _ _ _) (hit_pos _ _ _)) ?_
  rw [big,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (long.nonneg)]
  exact long.le_one

private theorem row_cost (p : Pad x M N Q c b a) (hm : Short N c a m)
    (hq : q ∈ Icc Q (2*Q)) (hn : n.Coprime q) :
    (∑ w ∈ Icc Q (2*Q), gross M Q (L x) a n m q w) ≤
      (M:ℝ)*L x^3/Q := by
  have hQ := p.qpos
  have hp := p.lone
  have hq' := mem_Icc.mp hq
  have ha : Icc Q (2*Q) ⊆ Icc 1 (2*Q) := Icc_subset_Icc hQ le_rfl
  unfold gross
  rw [sum_add_distrib, sum_comm, ← mul_sum]
  calc
    _ ≤ (6*(M:ℝ)/Q)*L x + M*L x/(Q:ℝ)^2*(L x*(2*Q)) := by
      apply add_le_add
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right (row_count p hq hn) (by positivity))
        rw [sum_mul]
        refine sum_le_sum fun l hl => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (div_row p hm (mem_Icc.mp hl).2) (hit_pos _ _ _)
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have he := common_sum ha (hQ.trans_le hq'.1) 0
        rw [Nat.cast_mul,Nat.cast_ofNat] at he
        exact he.trans (mul_le_mul_of_nonneg_right (p.tau _ (hq'.2.trans
            (p.near.bounds p.box.hx).2)) (by positivity))
    _ = (M:ℝ)*(6*L x + 2*L x^2)/Q := by field_simp
    _ ≤ _ := by
      have h := p.large
      have : 6*L x + 2*L x^2 ≤ L x^3 := by
        nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (L x))]
      gcongr

private theorem combine_cost {T : ℝ} (ht : 100 ≤ T) (hQ : 0 < Q) (hk : 0 < k)
    {A : Finset ℕ} (ha : (∑ _ ∈ A, (k:ℝ)) ≤ 2*Q) :
    (∑ _ ∈ A, (M:ℝ)*T^3/Q) ≤ M*T^4/k := by
  have hp : 0 ≤ T := by linarith
  rw [le_div_iff₀ (by positivity), sum_mul]
  simp_rw [mul_comm ((M:ℝ)*T^3/Q) (k:ℝ)]
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (M:ℝ)*T^3/Q)).trans
  calc
    _ = (M:ℝ)*T^3*2 := by field_simp
    _ ≤ (M:ℝ)*T^3*T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

def eligible (Q n m : ℕ) (a : ℤ) (u : ℕ × ℕ) : Prop :=
  u.1 ∈ Icc Q (2*Q) ∧ u.2 ∈ Icc Q (2*Q) ∧ n.Coprime u.1 ∧ m.Coprime u.2 ∧
    (u.1.gcd u.2).Coprime a.natAbs

theorem cost_left (p : Pad x M N Q c b a) (ht : ‖majorHat 0‖ ≤ L x) (hm : Short N c a m)
    {E : Finset (ℕ × ℕ)} (hE : ∀ u ∈ E, eligible Q n m a u) (hk : 0 < k)
    (hd : ∀ u ∈ E, k ∣ u.1) :
    (∑ u ∈ E, ‖weighted M Q S r a n m u.1 u.2‖) ≤ M*L x^4/k := by
  let A := (Icc Q (2*Q)).filter fun q => n.Coprime q
  let B := A.filter fun q => k ∣ q
  have hsub : E ⊆ B ×ˢ Icc Q (2*Q) := by
    intro u hu
    obtain ⟨h1,h2,h3,_⟩ := hE u hu
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h1,h3⟩,hd u hu⟩,h2⟩
  have hB : (∑ _ ∈ B, (k:ℝ)) ≤ 2*Q := by
    have hA : A ⊆ Icc 1 (2*Q) :=
      (filter_subset _ _).trans (Icc_subset_Icc p.qpos le_rfl)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using multiples_sum hA hk
  calc
    _ ≤ ∑ u ∈ E, gross M Q (L x) a n m u.1 u.2 := by
      refine sum_le_sum fun u hu => ?_
      obtain ⟨h1,h2,h3,h4,h5⟩ := hE u hu
      exact weighted_le h5 p.qpos (mem_Icc.mp h1).1 (mem_Icc.mp h2).1 h3 h4 ht
    _ ≤ ∑ u ∈ B ×ˢ Icc Q (2*Q), gross M Q (L x) a n m u.1 u.2 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => gross_pos (zero_le_one.trans p.lone)
    _ ≤ ∑ _ ∈ B, (M:ℝ)*L x^3/Q := by
      rw [sum_product]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨h1,h2⟩ := mem_filter.mp (mem_filter.mp hq).1
      exact row_cost p hm h1 h2
    _ ≤ _ := combine_cost p.large p.qpos hk hB

theorem cost_right (p : Pad x M N Q c b a) (ht : ‖majorHat 0‖ ≤ L x) (hn : Short N c a n)
    {E : Finset (ℕ × ℕ)} (hE : ∀ u ∈ E, eligible Q n m a u) (hk : 0 < k)
    (hd : ∀ u ∈ E, k ∣ u.2) :
    (∑ u ∈ E, ‖weighted M Q S r a n m u.1 u.2‖) ≤ M*L x^4/k := by
  let T := E.image Prod.swap
  have hT : ∀ u ∈ T, eligible Q m n a u := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨h1,h2,h3,h4,h5⟩ := hE v hv
    exact ⟨h2,h1,h4,h3, by simpa only [Prod.fst_swap,Prod.snd_swap,Nat.gcd_comm v.2] using h5⟩
  have hk' : ∀ u ∈ T, k ∣ u.1 := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact hd v hv
  refine le_trans ?_ (cost_left (S:=S) (r:=r) p ht hn hT hk hk')
  unfold T
  rw [sum_image Prod.swap_injective.injOn]
  refine sum_le_sum fun u _ => le_of_eq ?_
  simp only [weighted,Prod.fst_swap,Prod.snd_swap,cross,Nat.lcm_comm u.2,
    mul_comm (band Q S r u.2), mul_comm (hit a u.2 _)]

end Frame

end TDAP.Complete
end
