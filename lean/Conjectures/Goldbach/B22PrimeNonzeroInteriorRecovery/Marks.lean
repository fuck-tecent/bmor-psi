import Conjectures.Goldbach.B22PrimeNonzeroInteriorRecovery.Base
namespace GBNZ
noncomputable section
open Finset Filter
open scoped Classical Topology

lemma atom_info {n : ℕ} {a : Atom} (ha : a ∈ A n) :
    a.1 ∈ Icc 1 n ∧ a.2.1 ∈ a.1.divisors ∧ a.2.1 ≤ B₂ n ∧
      a.2.1 * (a.1 / a.2.1) = a.1 := by
  obtain ⟨hm,h⟩ := mem_sigma.mp ha
  obtain ⟨hd,_,hb,_⟩ := mem_filter.mp (mem_sigma.mp h).1
  exact ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2,
    Nat.lt_succ_iff.mp (mem_range.mp hm)⟩, hd,hb,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)⟩

lemma ypow (n : ℕ) : Y n ^ 3 ≤ U n := by
  apply Nat.le_floor
  rw [Nat.cast_pow]
  calc
    _ ≤ ((n:ℝ)^(1/48:ℝ))^3 := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
    _ = _ := by rw [← Real.rpow_mul_natCast (by positivity)]; norm_num

lemma ysq (n : ℕ) : Y n ^ 2 ≤ U n := by
  by_cases hy : Y n = 0
  · simp [hy]
  exact (Nat.pow_le_pow_right (by omega : 0 < Y n) (by decide : 2 ≤ 3)).trans (ypow n)

lemma ule {n a : ℕ} (hn : 1 ≤ n) (ha : 0 < a) (hb : a ≤ B₂ n) : U n ≤ D n a := by
  have hu : (U n:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hv : (a:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
  apply Nat.le_sqrt.mpr
  rw [Nat.le_div_iff_mul_le ha, mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_floor
  rw [Nat.cast_mul]
  refine (mul_le_mul hu hv (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

lemma mark_dvd {n r a k : ℕ} (h : mark n r a k ≠ 0) : r ∈ k.divisors := by
  by_contra hh
  exact h (ite_eq_right hh)

lemma support {n r a k : ℕ} (hn : 1 ≤ n) (ha : 0 < a) (hb : a ≤ B₂ n)
    (hk : a*k ≤ n) (hg : goodPhysical n (a*k)) (hm : mark n r a k ≠ 0) :
    r ∈ marks n := by
  have hr := mark_dvd hm
  have hd := Nat.dvd_of_mem_divisors hr
  have hd' : r ∣ a*k := dvd_mul_of_dvd_right hd _
  rw [mark, ite_eq_left hr] at hm
  have hΛ := left_ne_zero_of_mul hm
  change mangoldt r - (if r ≤ D n a then mangoldt r else 0) ≠ 0 at hΛ
  have hu : D n a < r := by
    by_contra! h
    exact hΛ (by rw [ite_eq_left h,sub_self])
  rw [ite_eq_right (not_le.mpr hu),sub_zero] at hΛ
  have hur := (ule hn ha hb).trans_lt hu
  have hy : Y n < r := by nlinarith [ysq n]
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hur,(Nat.le_of_dvd (Nat.mul_pos ha
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hr).2)) hd').trans hk⟩,?_,?_⟩
  · obtain ⟨p,b,hp,hb',rfl⟩ := (isPrimePow_nat_iff _).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    by_cases h1 : b = 1
    · simpa [h1] using hp
    have hlarge : Y n < p^(b/2) := by
      by_contra! h
      have hle : p^b ≤ (p^(b/2))^3 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right hp.pos (by omega)
      exact (not_le.mpr hur) (hle.trans ((Nat.pow_le_pow_left h 3).trans (ypow n)))
    apply False.elim
    apply hg.2 _ hlarge
    rw [← pow_mul]
    exact dvd_trans (pow_dvd_pow _ (by omega : b/2*2 ≤ b)) hd'
  · intro h
    exact (not_le.mpr hy) ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hn)
      (Nat.dvd_gcd hd' h)).trans hg.1)

lemma R_sum (n a k : ℕ) :
    R n a k = ∑ r ∈ k.divisors, mark n r a k := by
  unfold R
  rw [mul_comm (M - _),mul_assoc, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun r j => (mangoldt - trunc mangoldt (D n a)) r *
      ((M - trunc M (D n a)) * zeta) j)]
  exact sum_congr rfl fun r hr => (ite_eq_left hr).symm

lemma rest_sum {n : ℕ} {a : Atom} (ha : a ∈ A n) :
    weight (goodRest n) a = ∑ r ∈ marks n, weight (goodMark n r) a := by
  obtain ⟨hx,hd,hb,he⟩ := atom_info ha
  obtain ⟨hx,hxn⟩ := mem_Icc.mp hx
  unfold weight goodRest goodMark choose
  by_cases hg : goodPhysical n (a.2.1 * (a.1 / a.2.1))
  · simp only [ite_eq_left hg, ← Complex.ofReal_sum, ← mul_sum, R_sum]
    have heq : (∑ r ∈ (a.1/a.2.1).divisors, mark n r a.2.1 (a.1/a.2.1)) =
        ∑ r ∈ marks n, mark n r a.2.1 (a.1/a.2.1) := by
      rw [← sum_filter_of_ne (p := fun r => r ∈ marks n) (fun r _ hr =>
        support (hx.trans hxn) (Nat.pos_of_mem_divisors hd) hb (he.le.trans hxn) hg hr),
        filter_mem_eq_inter, inter_comm, ← filter_mem_eq_inter]
      exact sum_filter_of_ne fun _ _ h => mark_dvd h
    rw [heq]
  · simp [hg]

lemma gm_support {n r : ℕ} {a : Atom} (ha : a ∈ A n)
    (h : weight (goodMark n r) a ≠ 0) : r ∈ a.1.divisors := by
  obtain ⟨_,hd,_,he⟩ := atom_info ha
  have hm : mark n r a.2.1 (a.1 / a.2.1) ≠ 0 := by
    intro hz
    exact h (by simp [weight,goodMark,choose,hz])
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors (mark_dvd hm)).trans
    (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)), (Nat.mem_divisors.mp hd).2⟩

def adjacent (n x y : ℕ) : Prop :=
  ∃ r ∈ x.divisors, ∃ s ∈ y.divisors, near n r s

def indepPair (n : ℕ) (a b : Atom) :=
  if a.1.gcd b.1 ≤ Y n ^ 2 ∧ ¬selected n a b then
    weight (goodRest n) a * weight (goodRest n) b else (0 : ℂ)

lemma off_bound {n r s : ℕ} {a : Atom} (ha : a ∈ A n) :
    weight (offMark n r s) a = if s ∣ a.1 then 0 else weight (goodMark n r) a := by
  have he := (atom_info ha).2.2.2
  by_cases h : s ∣ a.1 <;> simp [weight,offMark,choose,he,goodMark,h]

lemma pair_eq {n : ℕ} {a b : Atom} (ha : a ∈ A n) (hb : b ∈ A n)
    (hadj : ¬adjacent n a.1 b.1) : pairWeight n a b = indepPair n a b := by
  unfold pairWeight indepPair
  by_cases hp : a.1.gcd b.1 ≤ Y n ^ 2 ∧ ¬selected n a b
  · rw [ite_eq_left hp,ite_eq_left hp, rest_sum ha, rest_sum hb, sum_mul]
    refine sum_congr rfl fun r hr => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [off_bound ha, off_bound hb]
    by_cases hz : weight (goodMark n r) a = 0
    · simp [hz,choose]
    by_cases hz' : weight (goodMark n s) b = 0
    · simp [hz',choose]
    have hrd := gm_support ha hz
    have hsd := gm_support hb hz'
    have hno : ¬near n r s := fun h => hadj ⟨r,hrd,s,hsd,h⟩
    have hpos := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hrd).2
    have hcross (d : ℕ) (hd : d ∈ marks n) (hx : d ∣ a.1) (hy : d ∣ b.1) : False :=
      (not_le.mpr (show U n < d from (mem_Icc.mp (mem_filter.mp hd).1).1))
        ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hx hy)).trans
        (hp.1.trans (ysq n)))
    simp [choose,hno, show ¬s ∣ a.1 from fun h => hcross s hs h (Nat.dvd_of_mem_divisors hsd),
      show ¬r ∣ b.1 from hcross r hr (Nat.dvd_of_mem_divisors hrd)]
  · simp [hp]
end
end GBNZ
