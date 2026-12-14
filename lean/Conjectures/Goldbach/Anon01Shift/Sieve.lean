import Conjectures.Goldbach.Anon01Shift.Reduction
import Conjectures.Goldbach.Ms03WeightedBonferroniAndTwoClassApSieve
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

/- In a hyperbola decomposition n = d*u*v, put l = d*u.
Exclude the two residue classes corresponding to l*v and l*v+h.
Remove each prime dividing l*h before using the two-class bound. -/



noncomputable section
open Finset Filter
open scoped Classical
namespace DeltaShift

def psum (P : Finset ℕ) := ∑ p ∈ P, (1:ℝ)/p

def clean (Q : Finset ℕ) (l h : ℕ) := Q \ hits Q (l*h)

def pass (P : Finset ℕ) (l h v : ℕ) : Prop :=
  ∀ p ∈ P, ¬ p ∣ l*v ∧ ¬ p ∣ l*v+h

def survivors (P : Finset ℕ) (l h M : ℕ) : Finset ℕ :=
  (Icc 1 M).filter (pass P l h)

def cost (P : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ k ∈ Icc 0 (2*m), (2:ℝ)^k * (Nat.choose P.card k : ℝ)

lemma clean_mem {Q : Finset ℕ} {p l h : ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p)
    (hp : p ∈ clean Q l h) : p ∈ Q ∧ p.Prime ∧ ¬ p ∣ l ∧ ¬ p ∣ h := by
  obtain ⟨hq,hd⟩ := mem_sdiff.mp hp
  refine ⟨hq,hQ p hq,?_⟩
  have h1 : ¬ p ∣ l*h := fun he => hd (mem_hits.mpr ⟨hq,he⟩)
  exact not_or.mp (mt (hQ p hq).dvd_mul.mpr h1)

lemma no_collision {l h p v : ℕ} (hph : ¬ p ∣ h) :
    ¬ (p ∣ l*v ∧ p ∣ l*v+h) := fun hh => hph ((Nat.dvd_add_right hh.1).mp hh.2)

lemma pass_product {P : Finset ℕ} {l h : ℕ}
    (hp : ∀ p ∈ P, ¬ p ∣ h) (t : ℕ) :
    (if pass P l h (t+1) then (1:ℝ) else 0) =
      ∏ p ∈ P, (1 - ((if (p:ℤ) ∣ (l:ℤ) + t*(l:ℤ) then (1:ℝ) else 0) +
        (if (p:ℤ) ∣ (l:ℤ) + t*(l:ℤ) + h then (1:ℝ) else 0))) := by
  have he : (l:ℤ)+t*(l:ℤ) = ((l*(t+1):ℕ):ℤ) := by push_cast; ring
  simp only [he, ← Nat.cast_add, Int.natCast_dvd_natCast]
  split
  · rename_i ht
    symm
    exact prod_eq_one fun p h => by simp [(ht p h).1,(ht p h).2]
  · rename_i ht
    unfold pass at ht
    push Not at ht
    obtain ⟨p,hp',hbad⟩ := ht
    symm
    refine prod_eq_zero hp' ?_
    by_cases h1 : p ∣ l*(t+1)
    · have h2 : ¬ p ∣ l*(t+1)+h := fun h2 => no_collision (hp p hp') ⟨h1,h2⟩
      simp [h1,h2]
    · simp [h1,hbad h1]

lemma prod_sieve {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    ∏ p ∈ P, (1 - (2:ℝ)/p) ≤ Real.exp (-(2*psum P)) := by
  have hsum : -(2*psum P) = ∑ p ∈ P, -(2:ℝ)/(p:ℝ) := by
    rw [psum,mul_sum,← sum_neg_distrib]
    exact sum_congr rfl fun p _ => by ring
  rw [hsum,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p h => sub_nonneg.mpr (div_le_one_of_le₀
    (by exact_mod_cast (hp p h).two_le) (by positivity))) ?_
  intro p _
  rw [neg_div]
  linarith [Real.add_one_le_exp (-((2:ℝ)/(p:ℝ)))]

lemma sieve_bound {P : Finset ℕ} {M l h : ℕ}
    (hM : 1 ≤ M) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hp : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ l ∧ ¬ p ∣ h) (m : ℕ) :
    ((survivors P l h M).card:ℝ) ≤
      M * (Real.exp (-(2*psum P)) + (2*psum P)^(2*m+1) / (Nat.factorial (2*m+1):ℝ)) +
        cost P m := by
  have hclass := Conjectures.Goldbach.Ms03WeightedBonferroniAndTwoClassApSieve.2 M l m l h P (fun _ => 1) (fun _ => 1)
    hM hl (by omega) (fun p h => ⟨(hp p h).1,mt Int.natCast_dvd_natCast.mp (hp p h).2.2,
      (hp p h).2.1⟩) (fun _ _ => by norm_num)
  have hdec (a b : ℤ) : @ite ℝ (a ∣ b) (Classical.propDecidable _) 1 0 =
      (if a ∣ b then 1 else 0) := by
    rw [Subsingleton.elim (Classical.propDecidable (a ∣ b)) (inferInstance : Decidable (a ∣ b))]
  dsimp only at hclass
  rw [survivors,card_filter,Nat.cast_sum,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  have hsum : (∑ p ∈ P, (2:ℝ)/p) = 2*psum P := by
    rw [psum,mul_sum]
    exact sum_congr rfl fun p _ => by ring
  simp only [hdec,one_add_one_eq_two,hsum] at hclass
  refine le_trans (le_of_eq ?_) (hclass.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (prod_sieve fun p h => (hp p h).1) le_rfl)
      (Nat.cast_nonneg _)) le_rfl))
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.cast_ite,Nat.cast_one,Nat.cast_zero, add_comm 1 t]
  exact pass_product (fun p h => (hp p h).2.2) t

end DeltaShift
end

noncomputable section
open Finset Filter
namespace DeltaShift

def depth (L : ℝ) := ⌈16*Real.log L⌉₊

lemma factorial_loss {k : ℕ} {s L : ℝ} (hl : 1 ≤ Real.log L) (hl0 : 0 < L)
    (hs : 0 ≤ s) (hs' : s ≤ 2*Real.log L) (hk : 32*Real.log L ≤ (k:ℝ)) :
    (2*s)^k / (Nat.factorial k:ℝ) ≤ L ^ (-(99/50):ℝ) := by
  have hlow : Real.exp ((k:ℝ)/2) ≤ (2:ℝ)^k := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) k]
  have h1 := Real.pow_div_factorial_le_exp (2*(2*s)) (by positivity) k
  rw [mul_pow, mul_div_assoc] at h1
  rw [Real.rpow_def_of_pos hl0]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < 2^k)
  refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hlow (Real.exp_pos _).le))
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

lemma cost_bound {P : Finset ℕ} {x : ℝ} (hx : 1 ≤ x) (hp : (P.card:ℝ) ≤ Real.exp x)
    (m : ℕ) : cost P m ≤ Real.exp ((2*(m:ℝ)+1)*(2*x+1)) := by
  have h := Real.exp_pos x
  have h2 : 2*(P.card:ℝ) ≤ Real.exp (2*x) := by
    rw [two_mul x, Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp x]) hp (Nat.cast_nonneg _) h.le
  have hx0 : 0 < x := by linarith
  have hm0 : (2:ℝ)*m+1 ≤ Real.exp (2*(m:ℝ)+1) := by
    linarith [Real.add_one_le_exp (2*(m:ℝ)+1)]
  refine (sum_le_card_nsmul _ _ (Real.exp (((2*m:ℕ):ℝ)*(2*x))) ?_).trans ?_
  · intro k hk
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.choose_le_pow P.card k))
      (by positivity : 0 ≤ (2:ℝ)^k)).trans ?_
    rw [Nat.cast_pow, ← mul_pow, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (by positivity) h2 k).trans (pow_le_pow_right₀
      (Real.one_le_exp (by positivity)) (mem_Icc.mp hk).2)
  · rw [nsmul_eq_mul,Nat.card_Icc,Nat.sub_zero]
    push_cast
    refine (mul_le_mul_of_nonneg_right hm0 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith

lemma cost_low {P : Finset ℕ} {L y : ℝ} (hl : 1 ≤ Real.log L)
    (hy : 1 ≤ y) (hp : (P.card:ℝ) ≤ Real.exp y)
    (hsmall : 2000 * Real.log L * y ≤ L) :
    cost P (depth L) ≤ Real.exp (L/10) := by
  refine (cost_bound hy hp _).trans (Real.exp_le_exp.mpr ?_)
  have hu : (depth L:ℝ) ≤ 17*Real.log L := by
    refine (Nat.ceil_lt_add_one (by linarith : 0 ≤ 16*Real.log L)).le.trans ?_
    linarith
  have hl0 : 0 < Real.log L := by linarith
  have hy0 : 0 < y := by linarith
  refine (mul_le_mul (show 2*(depth L:ℝ)+1 ≤ 35*Real.log L by linarith)
    (show 2*y+1 ≤ 3*y by linarith) (by positivity) (by positivity)).trans ?_
  linarith [mul_nonneg hl0.le hy0.le]

lemma sieve_budget {P : Finset ℕ} {M l h : ℕ} {L y : ℝ}
    (hM : 1 ≤ M) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hp : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ l ∧ ¬ p ∣ h)
    (hL : 1 ≤ Real.log L) (hL0 : 0 < L)
    (hy : 1 ≤ y) (hP : (P.card:ℝ) ≤ Real.exp y)
    (hsmall : 2000 * Real.log L * y ≤ L)
    (hs : 99/100 * Real.log L ≤ psum P) (hs' : psum P ≤ 2 * Real.log L)
    (hsize : Real.exp (L/4) ≤ (M:ℝ)) :
    ((survivors P l h M).card:ℝ) ≤ 3*M*L^(-(99/50):ℝ) := by
  have hl0 : 0 < Real.log L := by linarith
  have hlx : 2000 * Real.log L ≤ L := le_trans
    (le_mul_of_one_le_right (by positivity) hy) hsmall
  have hcost : cost P (depth L) ≤ M * L^(-(99/50):ℝ) := by
    refine (cost_low hL hy hP hsmall).trans ?_
    rw [Real.rpow_def_of_pos hL0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hprim : Real.exp (-(2*psum P)) ≤ L^(-(99/50):ℝ) := by
    rw [Real.rpow_def_of_pos hL0, Real.exp_le_exp]
    linarith
  have hm : 32*Real.log L ≤ ((2*depth L+1:ℕ):ℝ) := by
    push_cast
    linarith [show 16*Real.log L ≤ (depth L:ℝ) from Nat.le_ceil _]
  have he := factorial_loss hL hL0 (by linarith) hs' hm
  refine (sieve_bound hM hl hh hp (depth L)).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hprim he) (Nat.cast_nonneg _))
    hcost).trans_eq (by ring)

end DeltaShift
end

noncomputable section
open Finset Filter
namespace DeltaShift

lemma psum_nonneg (P : Finset ℕ) : 0 ≤ psum P :=
  sum_nonneg fun _ _ => by positivity

lemma psum_mono {P Q : Finset ℕ} (h : P ⊆ Q) : psum P ≤ psum Q :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

lemma hit_loss {Q : Finset ℕ} {H l : ℕ}
    (hp : ∀ p ∈ Q, Nat.Prime p) (hl : 8 ≤ Real.log H)
    (hw : ∀ p ∈ Q, Real.log H ^ 2 ≤ (p:ℝ)) (hl1 : 0 < l) (hl2 : l ≤ H) :
    psum (hits Q l) ≤ 1/2 := by
  have hl0 : 0 < Real.log H := by linarith
  have hc := hits_le hp (X := H) (by linarith) hl1 (by omega)
  refine (sum_le_card_nsmul _ _ (1/Real.log H ^ 2) ?_).trans ?_
  · intro p h
    exact one_div_le_one_div_of_le (by positivity) (hw p (mem_hits.mp h).1)
  · rw [nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity)]
    nlinarith

lemma clean_loss {Q : Finset ℕ} {H l h : ℕ}
    (hp : ∀ p ∈ Q, Nat.Prime p) (hl : 8 ≤ Real.log H)
    (hw : ∀ p ∈ Q, Real.log H ^ 2 ≤ (p:ℝ))
    (hl1 : 0 < l) (hl2 : l ≤ H) (hh1 : 0 < h) (hh2 : h ≤ H) :
    psum Q - 1 ≤ psum (clean Q l h) := by
  have hu : hits Q (l*h) ⊆ hits Q l ∪ hits Q h := by
    intro p hq
    obtain ⟨hq,hd⟩ := mem_hits.mp hq
    exact mem_union.mpr (((hp p hq).dvd_mul.mp hd).imp (fun h => mem_hits.mpr ⟨hq,h⟩)
      (fun h => mem_hits.mpr ⟨hq,h⟩))
  have he : psum (hits Q (l*h)) ≤ 1 := by
    refine (psum_mono hu).trans ?_
    have h1 := hit_loss hp hl hw hl1 hl2
    have h2 := hit_loss hp hl hw hh1 hh2
    have h3 := psum_nonneg (hits Q l ∩ hits Q h)
    have he : psum (hits Q l ∪ hits Q h) + psum (hits Q l ∩ hits Q h) =
        psum (hits Q l) + psum (hits Q h) := sum_union_inter
    linarith
  rw [clean,psum,psum,sum_sdiff_eq_sub (show hits Q (l*h) ⊆ Q from filter_subset _ _)]
  exact sub_le_sub_left he _

lemma logs_lower {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C*Real.log x ≤ x^a := by
  filter_upwards [(isLittleO_log_rpow_atTop ha).bound (by positivity : 0 < 1/(|C|+1)),
    eventually_ge_atTop 1] with x h hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) a), one_div, inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at h
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    (Real.log_nonneg hx)).trans h

lemma logs_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, 2000*Real.log L*L^(1-a) ≤ L := by
  filter_upwards [logs_lower ha 2000, eventually_gt_atTop 0] with L h hl
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hl.le (1-a))).trans_eq ?_
  rw [← Real.rpow_add hl, add_sub_cancel, Real.rpow_one]

end DeltaShift
end

noncomputable section
open Finset Filter
open scoped Classical
namespace DeltaShift

def coarse (z n : ℕ) : Prop := 1 ≤ n ∧ ∀ p ∈ n.primeFactors, z < p

def largePart (z H : ℕ) := (Icc 1 H).filter (coarse z)

lemma coarse.avoid {z n p : ℕ} (hn : coarse z n)
    (hp : p.Prime) (hpz : p ≤ z) : ¬ p ∣ n :=
  fun hd => (hn.2 p (Nat.mem_primeFactors.mpr ⟨hp,hd,Nat.ne_zero_of_lt hn.1⟩)).not_ge hpz

lemma coarse.factor {z n u : ℕ} (hn : coarse z n) (hu : u ∣ n) : coarse z u := by
  refine ⟨Nat.pos_of_dvd_of_pos hu hn.1,fun p hp => hn.2 p ?_⟩
  obtain ⟨h,hp',_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨h,hp'.trans hu,Nat.ne_zero_of_lt hn.1⟩

lemma coarse.cop {z n u : ℕ} (hn : coarse z n) (hu : 0 < u) (huz : u ≤ z) : n.Coprime u :=
  Nat.coprime_of_dvd fun _ hp hd hd' => hn.avoid hp ((Nat.le_of_dvd hu hd').trans huz) hd

lemma harmonic_real (n : ℕ) : (harmonic n : ℝ) = ∑ i ∈ Icc 1 n, (1:ℝ)/i := by
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

lemma harmonic_top {H : ℕ} (hl : 1 ≤ Real.log H) :
    ∑ n ∈ Icc 1 H, (1:ℝ)/n ≤ 2 * Real.log H := by
  rw [← harmonic_real]
  exact (harmonic_le_one_add_log H).trans (by linarith)

lemma rough_harmonic (z H : ℕ) (hz : z ≤ H) :
    (∑ u ∈ largePart z H, (1:ℝ)/u) * (harmonic z:ℝ) ≤ harmonic (H^2) := by
  let S := largePart z H ×ˢ Icc 1 z
  let i : ℕ × ℕ → ℕ := fun x => x.1*x.2
  have hd (x y : ℕ × ℕ) (hx : x ∈ S) (hy : y ∈ S) (he : i x = i y) : x.1 ∣ y.1 := by
    have hx' := (mem_filter.mp (mem_product.mp hx).1).2
    have hy' := mem_Icc.mp (mem_product.mp hy).2
    apply (coarse.cop hx' hy'.1 hy'.2).dvd_of_dvd_mul_right
    rw [← show x.1*x.2 = y.1*y.2 from he]
    exact dvd_mul_right _ _
  have hi : Set.InjOn i S := by
    intro x hx y hy he
    have ht := Nat.dvd_antisymm (hd x y hx hy he) (hd y x hy hx he.symm)
    have hx' := (mem_filter.mp (mem_product.mp hx).1).2
    apply Prod.ext ht
    refine Nat.eq_of_mul_eq_mul_left hx'.1 ?_
    exact he.trans (by rw [ht])
  have hm : S.image i ⊆ Icc 1 (H^2) := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    obtain ⟨hx1,hx2⟩ := mem_Icc.mp (mem_filter.mp h1).1
    obtain ⟨hy1,hy2⟩ := mem_Icc.mp h2
    rw [sq]
    exact mem_Icc.mpr ⟨Nat.mul_pos hx1 hy1,Nat.mul_le_mul hx2 (hy2.trans hz)⟩
  rw [harmonic_real, harmonic_real, sum_mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by positivity))
  rw [sum_image hi,show S = _ from rfl,sum_product]
  refine le_of_eq (sum_congr rfl fun u _ => sum_congr rfl fun j _ => ?_)
  dsimp only [i]
  rw [Nat.cast_mul,div_mul_div_comm,one_mul]

lemma rough_harmonic_le {α L : ℝ} {z H : ℕ} (hl : 1 ≤ L) (hL : L = Real.log H)
    (hz : z ≤ H) (hz' : z = ⌊Real.exp (L^(1-α))⌋₊) :
    (∑ u ∈ largePart z H, (1:ℝ)/u) ≤ 3*L^α := by
  have hl0 : 0 < L := by linarith
  have h1 : L^(1-α) ≤ (harmonic z:ℝ) := by
    refine le_trans ?_ (log_add_one_le_harmonic z)
    have h : Real.exp (L^(1-α)) < (z:ℝ)+1 := by rw [hz']; exact Nat.lt_floor_add_one _
    simpa only [Real.log_exp,Nat.cast_add,Nat.cast_one] using
      Real.log_le_log (Real.exp_pos _) (show Real.exp (L^(1-α)) ≤ ((z+1:ℕ):ℝ) by
        push_cast; exact h.le)
  have hh := harmonic_le_one_add_log (H^2)
  rw [Nat.cast_pow,Real.log_pow,← hL] at hh
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hl0 (1-α))
  rw [mul_assoc,← Real.rpow_add hl0,add_sub_cancel,Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left h1 (sum_nonneg fun _ _ => by positivity)).trans
    ((rough_harmonic z H hz).trans ?_)
  push_cast at hh
  linarith

end DeltaShift
end

noncomputable section
open Finset Filter
open scoped Classical
namespace DeltaShift

def shortDiv (m : ℕ) := m.divisors.filter fun u => u ≤ m/u

lemma shortDiv_bound (m : ℕ) : m.divisors.card ≤ 2*(shortDiv m).card := by
  let S := m.divisors.filter fun u => ¬ u ≤ m/u
  have hinv (u : ℕ) (hu : u ∈ m.divisors) : m/(m/u) = u := by
    have h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)
    have hm : 0 < m := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2
    have hv : 0 < m/u := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hu))
      (Nat.pos_of_mem_divisors hu)
    exact (congrArg (fun n => n/(m/u)) h.symm).trans (Nat.mul_div_cancel u hv)
  have hcard : S.card ≤ (shortDiv m).card := by
    apply card_le_card_of_injOn (fun u => m/u)
    · intro u hu
      obtain ⟨hu,h⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hu),
        (Nat.mem_divisors.mp hu).2⟩,?_⟩
      rw [hinv u hu]
      exact le_of_not_ge h
    · intro u hu v hv he
      exact (hinv u (mem_filter.mp hu).1).symm.trans
        ((congrArg (fun n => m/n) he).trans (hinv v (mem_filter.mp hv).1))
  have he : (shortDiv m).card + S.card = m.divisors.card :=
    card_filter_add_card_filter_not (fun u => u ≤ m/u)
  omega

def medium (H z d : ℕ) := (largePart z H).filter fun u => d*u^2 ≤ H

lemma short_sub {H z d m : ℕ} (hd : 1 ≤ d) (hm : coarse z m) (h : d*m ≤ H) :
    shortDiv m ⊆ medium H z d := by
  intro u hu
  obtain ⟨hu,hsmall⟩ := mem_filter.mp hu
  have hdv := Nat.dvd_of_mem_divisors hu
  have hle : m ≤ H := (Nat.le_mul_of_pos_left m hd).trans h
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hu,
    (Nat.le_of_dvd hm.1 hdv).trans hle⟩,hm.factor hdv⟩,?_⟩
  rw [sq]
  exact (Nat.mul_le_mul_left d ((Nat.mul_le_mul_left u hsmall).trans_eq
    (Nat.mul_div_cancel' hdv))).trans h

lemma survive_of_div {H z d m u h : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ z) (hd : 1 ≤ d)
    (hm : coarse z m) (hdm : d*m ≤ H) (hu : u ∈ shortDiv m)
    (hx : missed Q (d*m+h)) :
    m/u ∈ survivors (clean Q (d*u) h) (d*u) h (H/(d*u)) := by
  have hu' := (mem_filter.mp hu).1
  have hu0 := Nat.pos_of_mem_divisors hu'
  have hdv := Nat.dvd_of_mem_divisors hu'
  have he : d*u*(m/u) = d*m := by rw [mul_assoc,Nat.mul_div_cancel' hdv]
  have hc := hm.factor (Nat.div_dvd_of_dvd hdv)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hc.1,(Nat.le_div_iff_mul_le (Nat.mul_pos hd hu0)).mpr ?_⟩,?_⟩
  · rw [mul_comm,he]; exact hdm
  · intro p hp
    obtain ⟨hpQ,hp',hpn,_⟩ := clean_mem (fun p h => (hQ p h).1) hp
    refine ⟨mt hp'.dvd_mul.mp (not_or.mpr ⟨hpn,hc.avoid hp' (hQ p hpQ).2⟩),?_⟩
    rw [he]
    intro hdiv
    have hpin := mem_hits.mpr (show p ∈ Q ∧ p ∣ d*m+h from ⟨hpQ,hdiv⟩)
    rw [show hits Q (d*m+h) = ∅ from hx] at hpin
    exact notMem_empty p hpin

lemma envelope_abs (hD : DeltaMean.PrimeBound) {n : ℕ} (hn : 1 ≤ n) :
    |DeltaMean.a n| ≤ 2*(shortDiv n).card := by
  have h : |DeltaMean.a n| ≤ (n.divisors.card:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact DeltaMean.envelope hD n hn
  exact h.trans (by exact_mod_cast shortDiv_bound n)

lemma short_double {H z d : ℕ} {S : Finset ℕ} (hd : 1 ≤ d)
    (hs : ∀ m ∈ S, coarse z m ∧ d*m ≤ H) :
    ∑ m ∈ S, ((shortDiv m).card:ℝ) =
      ∑ u ∈ medium H z d, ((S.filter fun m => u ∈ shortDiv m).card:ℝ) := by
  calc
    _ = ∑ m ∈ S, ∑ u ∈ medium H z d, if u ∈ shortDiv m then (1:ℝ) else 0 := by
      refine sum_congr rfl fun m hm => ?_
      have he : (medium H z d).filter (fun u => u ∈ shortDiv m) = shortDiv m := by
        ext u
        rw [mem_filter, and_iff_right_of_imp]
        exact fun hu => short_sub hd (hs m hm).1 (hs m hm).2 hu
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma hyperbola {H z d h : ℕ} {Q S : Finset ℕ} (hD : DeltaMean.PrimeBound)
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ z) (hd : 1 ≤ d)
    (hs : ∀ m ∈ S, coarse z m ∧ d*m ≤ H ∧ missed Q (d*m+h)) :
    ∑ m ∈ S, |DeltaMean.a m| ≤
      2 * ∑ u ∈ medium H z d, ((survivors (clean Q (d*u) h) (d*u) h (H/(d*u))).card:ℝ) := by
  refine (sum_le_sum fun m hm => envelope_abs hD (hs m hm).1.1).trans ?_
  rw [← mul_sum, short_double hd (fun m hm => ⟨(hs m hm).1,(hs m hm).2.1⟩)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => Nat.cast_le.mpr ?_) (by norm_num)
  apply card_le_card_of_injOn (fun m => m/u)
  · intro m hm
    obtain ⟨hm,hu⟩ := mem_filter.mp hm
    obtain ⟨hc,hdm,hmiss⟩ := hs m hm
    exact survive_of_div hQ hd hc hdm hu hmiss
  · intro m hm n hn he
    have hm' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp hm).2).1)
    have hn' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp hn).2).1)
    exact hm'.symm.trans ((congrArg (fun j => u*j) he).trans hn')

end DeltaShift
end

noncomputable section
open Finset Filter
open scoped Classical
namespace DeltaShift

lemma quotient_size {H d u : ℕ} (hl : 16 ≤ Real.log H)
    (hd : 1 ≤ d) (hu : 1 ≤ u) (hd' : (d:ℝ) ≤ Real.exp (Real.log H/4)) (hm : d*u^2 ≤ H) :
    Real.exp (Real.log H/4) ≤ ((H/(d*u):ℕ):ℝ) := by
  let Y := Real.exp (Real.log H/4)
  have hY : 4 ≤ Y := by unfold Y; linarith [Real.add_one_le_exp (Real.log H/4)]
  have hpos : 0 < H := (Nat.mul_pos hd (pow_pos hu 2)).trans_le hm
  have he : Y^4 = (H:ℝ) := by
    unfold Y
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show 4*(Real.log H/4)=Real.log H by ring, Real.exp_log (Nat.cast_pos.mpr hpos)]
  have h1 : 4*(d:ℝ)*Y^2 ≤ H := by
    have h2 : 4*(d:ℝ) ≤ Y*Y := mul_le_mul hY hd' (by positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq (by rw [← he]; ring)
  have h2 : (2*Y)*((d*u:ℕ):ℝ) ≤ H := by
    apply le_of_sq_le_sq _ (by positivity)
    have hmu : (d:ℝ)*u^2 ≤ H := by exact_mod_cast hm
    rw [Nat.cast_mul]
    refine le_trans ?_ (mul_le_mul h1 hmu (by positivity) (by positivity) |>.trans_eq
      (sq (H:ℝ)).symm)
    exact le_of_eq (by ring)
  have hdu : 0 < d*u := Nat.mul_pos hd hu
  have h3 : (H:ℝ) < ((((H/(d*u):ℕ):ℝ)+1) * ((d*u:ℕ):ℝ)) := by
    rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ H hdu
  have hf : 2*Y < ((H/(d*u):ℕ):ℝ)+1 :=
    lt_of_mul_lt_mul_right (h2.trans_lt h3) (Nat.cast_nonneg _)
  change Y ≤ _
  linarith

def localSieve (H : ℕ) (Q : Finset ℕ) : Prop :=
  ∀ h l : ℕ, 1 ≤ h → h ≤ H → 1 ≤ l → l ≤ H →
    Real.exp (Real.log H/4) ≤ ((H/l:ℕ):ℝ) →
    ((survivors (clean Q l h) l h (H/l)).card:ℝ) ≤
      3*((H/l:ℕ):ℝ)*Real.log H^(-(99/50):ℝ)

lemma rough_slice {H z d h : ℕ} {Q S : Finset ℕ} {α : ℝ}
    (hD : DeltaMean.PrimeBound) (hl : 16 ≤ Real.log H)
    (hh : 1 ≤ h) (hh' : h ≤ H) (hd : 1 ≤ d)
    (hd' : (d:ℝ) ≤ Real.exp (Real.log H/4)) (hz : z ≤ H)
    (hz' : z = ⌊Real.exp (Real.log H^(1-α))⌋₊)
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ z) (hsieve : localSieve H Q)
    (hs : ∀ m ∈ S, coarse z m ∧ d*m ≤ H ∧ missed Q (d*m+h)) :
    ∑ m ∈ S, |DeltaMean.a m| ≤
      18 * H * Real.log H^(α-99/50) * (1/(d:ℝ)) := by
  have hl0 : 0 < Real.log H := by linarith
  let A := 3*(H:ℝ) * Real.log H^(-(99/50):ℝ) * (1/(d:ℝ))
  have hA : 0 ≤ A := by unfold A; positivity
  have hs' (u : ℕ) (hu : u ∈ medium H z d) :
      ((survivors (clean Q (d*u) h) (d*u) h (H/(d*u))).card:ℝ) ≤ A*(1/u) := by
    obtain ⟨hu,hmu⟩ := mem_filter.mp hu
    have hu1 := (mem_filter.mp hu).2.1
    have hu2 : d*u ≤ H := (Nat.mul_le_mul_left _ (Nat.le_self_pow
      (by decide : 2 ≠ 0) u)).trans hmu
    refine (hsieve h (d*u) hh hh' (Nat.mul_pos hd hu1) hu2
      (quotient_size hl hd hu1 hd' hmu)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_div_le (m := H) (n := d*u)) (by norm_num : (0:ℝ) ≤ 3)) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul, div_eq_mul_inv, mul_inv]
    unfold A
    ring
  refine (hyperbola hD hQ hd hs).trans ?_
  have hu := (sum_le_sum hs').trans (sum_le_sum_of_subset_of_nonneg
    (show medium H z d ⊆ largePart z H from filter_subset _ _) fun _ _ _ => by positivity)
  rw [← mul_sum] at hu
  have wt := rough_harmonic_le (L := Real.log H) (by linarith) rfl hz hz'
  refine (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left wt hA))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold A
  rw [sub_eq_add_neg α,Real.rpow_add hl0]
  ring

end DeltaShift
end

noncomputable section
open Finset Filter ErdosStraus.PrimeEstimates.Mertens
namespace DeltaShift

def ceiling (α : ℝ) (H : ℕ) : ℕ := ⌊Real.exp (Real.log H^(1-α))⌋₊
def window (α : ℝ) (H : ℕ) : Finset ℕ :=
  primesUpTo (ceiling α H) \ primesUpTo (wide H)

lemma window_mem {α : ℝ} {H p : ℕ} :
    p ∈ window α H ↔ p.Prime ∧ wide H < p ∧ p ≤ ceiling α H := by
  rw [window, Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo]
  exact ⟨fun h => ⟨h.1.1, lt_of_not_ge fun hl => h.2 ⟨h.1.1,hl⟩, h.1.2⟩,
    fun h => ⟨⟨h.1,h.2.2⟩,fun hs => h.2.1.not_ge hs.2⟩⟩

lemma ceiling_le {α : ℝ} (hα : 0 < α) {H : ℕ} (hH : 1 ≤ H) (hl : 1 ≤ Real.log H) :
    ceiling α H ≤ H := by
  have hh : Real.log H^(1-α) ≤ Real.log H := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hl
      (show 1-α ≤ 1 by linarith)
  exact Nat.cast_le (α := ℝ) |>.mp (((Nat.floor_le (Real.exp_nonneg _)).trans
    (Real.exp_le_exp.mpr hh)).trans_eq (Real.exp_log (Nat.cast_pos.mpr hH)))

lemma window_card (α : ℝ) (H : ℕ) :
    ((window α H).card:ℝ) ≤ Real.exp (Real.log H^(1-α)) :=
  (Nat.cast_le.mpr (small_set (fun _ hp =>
    ⟨(window_mem.mp hp).1,(window_mem.mp hp).2.2⟩))).trans (Nat.floor_le (Real.exp_nonneg _))

lemma wide_small : ∀ᶠ H : ℕ in atTop,
    wide H ≤ ⌊Real.exp (Real.log H^(1/500:ℝ))⌋₊ := by
  filter_upwards [log_atTop.eventually_ge_atTop 2,
    log_atTop.eventually (logs_lower (by norm_num : (0:ℝ) < 1/500) 53)] with H hl hb
  have hl1 : 1 ≤ Real.log H := by linarith
  have hl0 : 0 < Real.log H := by linarith
  apply Nat.le_floor
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log H^52)).le.trans ?_
  refine le_trans ?_ (Real.exp_le_exp.mpr hb)
  have he : Real.exp (53*Real.log (Real.log H)) = Real.log H^53 := by
    simpa only [Nat.cast_ofNat,Real.exp_log hl0] using Real.exp_nat_mul (Real.log (Real.log H)) 53
  rw [he,pow_succ]
  nlinarith [one_le_pow₀ hl1 (n := 52)]

lemma loglog_atTop : Tendsto (fun H : ℕ => Real.log (Real.log H)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_atTop

lemma prime_scale : ∃ B : ℝ, 0 < B ∧ ∀ (L a : ℝ), 1 ≤ L → 0 ≤ a →
    |psum (primesUpTo ⌊Real.exp (L^a)⌋₊) - a*Real.log L| ≤ B := by
  obtain ⟨C,hc,hm⟩ := mertensSecond
  refine ⟨C+|mertensSecondConstant|,by positivity,fun L a hl ha => ?_⟩
  have hl0 : 0 < L := by linarith
  have hp := Real.one_le_rpow hl ha
  have he := hm (Real.exp (L^a)) (by linarith [Real.add_one_le_exp (L^a)])
  rw [Real.log_exp,Real.log_rpow hl0] at he
  have hq := he.trans (div_le_self hc.le hp)
  have heq : psum (primesUpTo ⌊Real.exp (L^a)⌋₊) - a*Real.log L =
      (primeReciprocalSum ⌊Real.exp (L^a)⌋₊ - (a*Real.log L + mertensSecondConstant)) +
      mertensSecondConstant := by
    change primeReciprocalSum _ - _ = _
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add hq le_rfl)

lemma window_mass {α : ℝ} (hα : 0 < α) (ha : α ≤ 1/500) :
    ∀ᶠ H : ℕ in atTop, 99/100*Real.log (Real.log H)+1 ≤ psum (window α H) ∧
      psum (window α H) ≤ 2*Real.log (Real.log H) := by
  obtain ⟨B,hB,hs⟩ := prime_scale
  filter_upwards [wide_small,log_atTop.eventually_ge_atTop 1,
    loglog_atTop.eventually_ge_atTop (1000*(B+1))] with H hsmall hl hlarge
  let L := Real.log H
  have hl' : 0 ≤ Real.log L := Real.log_nonneg hl
  let P := primesUpTo (ceiling α H)
  let W := primesUpTo (wide H)
  have hupper : |psum P - (1-α)*Real.log L| ≤ B := hs _ _ hl (by linarith)
  have hlower := (abs_le.mp (hs _ (1/500) hl (by norm_num))).2
  have hw : psum W ≤ psum (primesUpTo ⌊Real.exp (L^(1/500:ℝ))⌋₊) := by
    refine psum_mono fun p hp => ?_
    exact mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp hp).1,(mem_primesUpTo.mp hp).2.trans hsmall⟩
  have ht : psum P ≤ psum (window α H) + psum W := by
    have he : psum P = psum (window α H) + psum (P ∩ W) := by
      rw [show window α H = P \ W from rfl, psum, psum, psum, add_comm, sum_inter_add_sum_sdiff]
    exact he.le.trans (add_le_add le_rfl (psum_mono inter_subset_right))
  have ht' : psum (window α H) ≤ psum P := psum_mono sdiff_subset
  obtain ⟨h1,h2⟩ := abs_le.mp hupper
  change 1000*(B+1) ≤ Real.log L at hlarge
  change 99/100*Real.log L + 1 ≤ _ ∧ _ ≤ 2*Real.log L
  constructor
  · linarith only [hlarge,hB,h1,hw,hlower,ht,mul_le_mul_of_nonneg_right ha hl']
  · linarith only [hlarge,hB,h2,ht',mul_nonneg hα.le hl']

theorem window_sieve {α : ℝ} (hα : 0 < α) (ha : α ≤ 1/500) :
    ∀ᶠ H : ℕ in atTop, localSieve H (window α H) := by
  filter_upwards [window_mass hα ha, log_atTop.eventually_ge_atTop 8,
    loglog_atTop.eventually_ge_atTop 1, log_atTop.eventually (logs_small hα)]
    with H hmass hl hl' hc h l hh hh' hd hd' hsize
  let Q := window α H
  have hQ : ∀ p ∈ Q, Nat.Prime p := fun p hp => (window_mem.mp hp).1
  have hw : ∀ p ∈ Q, Real.log H ^ 2 ≤ (p:ℝ) := fun p hp =>
    (wide_ge (by linarith) (by decide)).trans (Nat.cast_le.mpr (window_mem.mp hp).2.1.le)
  have hbad := clean_loss hQ hl hw hd hd' hh hh'
  have hmono : psum (clean Q l h) ≤ psum Q := psum_mono sdiff_subset
  have hcard : ((clean Q l h).card:ℝ) ≤ Real.exp (Real.log H^(1-α)) :=
    (Nat.cast_le.mpr (card_le_card (show clean Q l h ⊆ Q from sdiff_subset))).trans
      (window_card α H)
  have hh0 : 0 < Real.log H := by linarith
  refine sieve_budget ((Nat.one_le_div_iff hd).mpr hd') hd hh ?_ hl' hh0
    (Real.one_le_rpow (by linarith) (by linarith)) hcard hc ?_ (hmono.trans hmass.2) hsize
  · exact fun p hp => (clean_mem hQ hp).2
  · exact (le_sub_iff_add_le.mpr hmass.1).trans hbad

lemma tiny_power {α : ℝ} (hα : 0 < α) (D : ℝ) (hD : 0 < D) :
    ∀ᶠ L : ℝ in atTop, L^(1-α) ≤ L/D := by
  filter_upwards [(tendsto_rpow_atTop hα).eventually_ge_atTop D,
    eventually_gt_atTop 0] with L h hl
  rw [Real.rpow_sub hl,Real.rpow_one]
  exact div_le_div_of_nonneg_left hl.le hD h

theorem window_band {α : ℝ} (hα : 0 < α) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, X ≤ H → H ≤ 4*X → band X (window α H) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (log_atTop.eventually (tiny_power hα 1000 (by norm_num)))
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop N] with X hx hn H hX hH p hp
  obtain ⟨hpr,hw,hz⟩ := window_mem.mp hp
  have hx0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hH0 : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hw' : wide X ≤ wide H := Nat.ceil_mono
    (pow_le_pow_left₀ (Real.log_natCast_nonneg X) (Real.log_le_log hx0 (Nat.cast_le.mpr hX)) 52)
  refine ⟨hpr,hw'.trans_lt hw,hz.trans ?_⟩
  have hH' : (H:ℝ) ≤ (X:ℝ)^2 := by
    exact_mod_cast hH.trans (by rw [sq]; exact Nat.mul_le_mul_right X hx)
  have hlog := Real.log_le_log hH0 hH'
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hsmall := hN H (hn.trans hX)
  refine Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (Real.exp_nonneg _)).trans
    (le_trans ?_ (Nat.le_ceil _)))
  rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp]
  linarith

end DeltaShift
end
