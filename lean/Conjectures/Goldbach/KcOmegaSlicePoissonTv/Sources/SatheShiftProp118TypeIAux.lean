import Mathlib
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftEuler
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp118Defs

-- Source: KcOmegaSatheShift.Prop118TypeIRed by whyself.
section
namespace KcSatheShift

noncomputable section

open Finset Filter
open scoped BigOperators Classical

def vOf (b : ℤ) (m q : ℕ) : ℕ := Int.toNat ((m * q : ℤ) + b)

def Rr (z : ℝ) (n : ℕ) : ℝ := if ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0

def wV (lam : ℝ) (x v : ℕ) : ℝ :=
  (∑ d ∈ Icc 1 (Ucut lam x),
      (if d ∣ v then (ArithmeticFunction.moebius d : ℝ) * Real.log ((v / d : ℕ) : ℝ) else 0)) -
  ∑ d ∈ Icc 1 (Ucut lam x), ∑ l ∈ Icc 1 (Ucut lam x),
      (if d * l ∣ v then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l
        else 0)

def Qset (lam η : ℝ) (b : ℤ) (x m : ℕ) : Finset ℕ :=
  (Finset.range (x + Int.natAbs b + 1)).filter (fun q =>
    Nat.Prime q ∧
    η * (x : ℝ) ≤ ((m * q : ℕ) : ℝ) + (b : ℝ) ∧
    ((m * q : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
    (x : ℝ) ^ lam < (q : ℝ) ∧ Pplus m ≤ q)

lemma card_Qset (lam η : ℝ) (b : ℤ) (x m : ℕ) : (Qset lam η b x m).card = piLam lam η b x m := rfl

def Ssum (lam η : ℝ) (b : ℤ) (x m : ℕ) : ℝ :=
  ∑ q ∈ Qset lam η b x m, Rr (zcut x) (vOf b m q) * wV lam x (vOf b m q)

def FvR (lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) (v : ℕ) : ℝ :=
  if η * (x : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ (x : ℝ) then
    ∑ a ∈ Aset.filter (fun a => a ∣ shiftNat b v), cLam lam x cs (shiftNat b v / a)
  else 0

lemma Fv_eq (lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) (v : ℕ) :
    Fv lam η b x Aset cs v = ((FvR lam η b x Aset cs v : ℝ) : ℂ) := by
  unfold Fv FvR; split_ifs <;> simp

lemma Rzf_eq (z : ℝ) (n : ℕ) : Rzf z n = ((Rr z n : ℝ) : ℂ) := by
  unfold Rzf Rr; split_ifs <;> simp

lemma Rr_mul (z : ℝ) {a c : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) :
    Rr z a * Rr z c = Rr z (a * c) := by
  unfold Rr
  rw [Nat.primeFactors_mul ha hc]
  by_cases h1 : ∀ p ∈ a.primeFactors, z < (p : ℝ) <;>
  by_cases h2 : ∀ p ∈ c.primeFactors, z < (p : ℝ)
  · rw [if_pos h1, if_pos h2, if_pos]; · ring
    intro p hp; rcases Finset.mem_union.mp hp with h | h
    · exact h1 p h
    · exact h2 p h
  · rw [if_pos h1, if_neg h2, if_neg]; · ring
    intro h; exact h2 (fun p hp => h p (Finset.mem_union_right _ hp))
  · rw [if_neg h1, if_pos h2, if_neg]; · ring
    intro h; exact h1 (fun p hp => h p (Finset.mem_union_left _ hp))
  · rw [if_neg h1, if_neg h2, if_neg]; · ring
    intro h; exact h1 (fun p hp => h p (Finset.mem_union_left _ hp))

lemma FvR_eq_zero_of_lt (lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ)
    (v : ℕ) (hv : x < v) : FvR lam η b x Aset cs v = 0 := by
  unfold FvR
  rw [if_neg]
  rintro ⟨_, h2⟩
  have : (x : ℝ) < v := by exact_mod_cast hv
  linarith

lemma sum_reindex_mul (x k : ℕ) (hk : 1 ≤ k) (F H : ℕ → ℝ) (hF : ∀ v, x < v → F v = 0) :
    ∑ g ∈ Icc 1 x, H g * F (k * g) =
      ∑ v ∈ Icc 1 x, (if k ∣ v then H (v / k) * F v else 0) := by
  rw [← Finset.sum_filter]
  have h1 : ∑ g ∈ Icc 1 x, H g * F (k * g) =
      ∑ g ∈ (Icc 1 x).filter (fun g => k * g ≤ x), H g * F (k * g) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g _
    split_ifs with h
    · rfl
    · rw [hF (k * g) (by omega), mul_zero]
  rw [h1]
  apply Finset.sum_nbij' (fun g => k * g) (fun v => v / k)
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_Icc] at hg ⊢
    refine ⟨⟨?_, hg.2⟩, Dvd.intro g rfl⟩
    nlinarith [hg.1.1]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_Icc] at hv ⊢
    obtain ⟨⟨h1, h2⟩, ⟨c, rfl⟩⟩ := hv
    rw [Nat.mul_div_cancel_left c (by omega)]
    refine ⟨⟨?_, ?_⟩, h2⟩
    · rcases Nat.eq_zero_or_pos c with h | h
      · subst h; simp at h1
      · exact h
    · nlinarith
  · intro g _
    exact Nat.mul_div_cancel_left g (by omega)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_Icc] at hv
    exact Nat.mul_div_cancel' hv.2
  · intro g _
    show H g * F (k * g) = H (k * g / k) * F (k * g)
    rw [Nat.mul_div_cancel_left g (by omega)]

lemma T1_eq (lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) :
    T1 lam η b x Aset cs = ((∑ v ∈ Icc 1 x, FvR lam η b x Aset cs v * (Rr (zcut x) v *
      ∑ d ∈ Icc 1 (Ucut lam x),
        (if d ∣ v then (ArithmeticFunction.moebius d : ℝ) * Real.log ((v / d : ℕ) : ℝ) else 0)) : ℝ)
      : ℂ) := by
  set z := zcut x
  set F := FvR lam η b x Aset cs
  have hF : ∀ v, x < v → F v = 0 := fun v hv => FvR_eq_zero_of_lt lam η b x Aset cs v hv
  have h1 : T1 lam η b x Aset cs = ((∑ d ∈ Icc 1 (Ucut lam x), ∑ g ∈ Icc 1 x,
      ((ArithmeticFunction.moebius d : ℝ) * Rr z d * Rr z g * Real.log (g : ℝ)) * F (d * g) : ℝ) : ℂ) := by
    simp only [T1, Rzf_eq, Fv_eq]; push_cast; rfl
  rw [h1]
  congr 1
  have h2 : ∀ d ∈ Icc 1 (Ucut lam x), ∑ g ∈ Icc 1 x,
      ((ArithmeticFunction.moebius d : ℝ) * Rr z d * Rr z g * Real.log (g : ℝ)) * F (d * g) =
      ∑ v ∈ Icc 1 x, (if d ∣ v then F v * (Rr z v *
        ((ArithmeticFunction.moebius d : ℝ) * Real.log ((v / d : ℕ) : ℝ))) else 0) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [sum_reindex_mul x d hd1 F _ hF]
    apply Finset.sum_congr rfl
    intro v hv
    split_ifs with hdv
    · have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
      have hq : v / d ≠ 0 := by
        intro h0; rcases (Nat.div_eq_zero_iff).mp h0 with h | h
        · omega
        · exact absurd (Nat.le_of_dvd (by omega) hdv) (by omega)
      have hR : Rr z d * Rr z (v / d) = Rr z v := by
        rw [Rr_mul z (by omega) hq, Nat.mul_div_cancel' hdv]
      rw [← hR]; ring
    · rfl
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs <;> simp

lemma T2_eq (lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) :
    T2 lam η b x Aset cs = ((∑ v ∈ Icc 1 x, FvR lam η b x Aset cs v * (Rr (zcut x) v *
      ∑ d ∈ Icc 1 (Ucut lam x), ∑ l ∈ Icc 1 (Ucut lam x),
        (if d * l ∣ v then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l
          else 0)) : ℝ) : ℂ) := by
  set z := zcut x
  set F := FvR lam η b x Aset cs
  have hF : ∀ v, x < v → F v = 0 := fun v hv => FvR_eq_zero_of_lt lam η b x Aset cs v hv
  have h1 : T2 lam η b x Aset cs = ((∑ d ∈ Icc 1 (Ucut lam x), ∑ l ∈ Icc 1 (Ucut lam x),
      ∑ g ∈ Icc 1 x, ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
        Rr z (d * l) * Rr z g) * F (d * l * g) : ℝ) : ℂ) := by
    simp only [T2, Rzf_eq, Fv_eq]; push_cast; rfl
  rw [h1]
  congr 1
  have h2 : ∀ d ∈ Icc 1 (Ucut lam x), ∀ l ∈ Icc 1 (Ucut lam x), ∑ g ∈ Icc 1 x,
      ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
        Rr z (d * l) * Rr z g) * F (d * l * g) =
      ∑ v ∈ Icc 1 x, (if d * l ∣ v then F v * (Rr z v *
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l)) else 0) := by
    intro d hd l hl
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hk : 1 ≤ d * l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    rw [sum_reindex_mul x (d * l) hk F _ hF]
    apply Finset.sum_congr rfl
    intro v hv
    split_ifs with hdv
    · have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
      have hq : v / (d * l) ≠ 0 := by
        intro h0; rcases (Nat.div_eq_zero_iff).mp h0 with h | h
        · omega
        · exact absurd (Nat.le_of_dvd (by omega) hdv) (by omega)
      have hR : Rr z (d * l) * Rr z (v / (d * l)) = Rr z v := by
        rw [Rr_mul z (by omega) hq, Nat.mul_div_cancel' hdv]
      rw [← hR]; ring
    · rfl
  rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun l hl => h2 d hd l hl))]
  rw [Finset.sum_congr rfl (fun d _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  split_ifs <;> simp

lemma T1_sub_T2 (lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) :
    T1 lam η b x Aset cs - T2 lam η b x Aset cs = ((∑ v ∈ Icc 1 x,
      FvR lam η b x Aset cs v * (Rr (zcut x) v * wV lam x v) : ℝ) : ℂ) := by
  rw [T1_eq, T2_eq, ← Complex.ofReal_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  unfold wV
  ring

lemma ti_le_Pplus {n p : ℕ} (hp : p ∈ n.primeFactors) : p ≤ Pplus n := by
  unfold Pplus
  rw [dif_pos ⟨p, hp⟩]
  exact Finset.le_max' _ p hp

lemma ti_Pplus_mem {n : ℕ} (h : n.primeFactors.Nonempty) : Pplus n ∈ n.primeFactors := by
  unfold Pplus
  rw [dif_pos h]
  exact Finset.max'_mem _ _

lemma ti_Pplus_le {n q : ℕ} (hq : 1 ≤ q) (h : ∀ p ∈ n.primeFactors, p ≤ q) : Pplus n ≤ q := by
  unfold Pplus
  split_ifs with hn
  · exact Finset.max'_le _ _ _ h
  · exact hq

lemma ti_Pplus_mul_prime {e q : ℕ} (hq : q.Prime) (he : e ≠ 0) (h : ∀ p ∈ e.primeFactors, p ≤ q) :
    Pplus (e * q) = q := by
  have hmem : q ∈ (e * q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, Dvd.intro_left e rfl, Nat.mul_ne_zero he hq.ne_zero⟩
  apply le_antisymm
  · apply ti_Pplus_le hq.one_lt.le
    intro p hp
    rw [Nat.primeFactors_mul he hq.ne_zero] at hp
    rcases Finset.mem_union.mp hp with h1 | h1
    · exact h p h1
    · rw [Nat.Prime.primeFactors hq] at h1; rw [Finset.mem_singleton.mp h1]
  · exact ti_le_Pplus hmem

lemma vOf_cast_int {b : ℤ} {m q : ℕ} (hpos : 0 ≤ (m * q : ℤ) + b) :
    ((vOf b m q : ℕ) : ℤ) = (m * q : ℤ) + b :=
  Int.toNat_of_nonneg hpos

lemma vOf_cast_real {b : ℤ} {m q : ℕ} (hpos : 0 ≤ ((m * q : ℕ) : ℝ) + (b : ℝ)) :
    ((vOf b m q : ℕ) : ℝ) = ((m * q : ℕ) : ℝ) + (b : ℝ) := by
  have hi : (0 : ℤ) ≤ (m * q : ℤ) + b := by
    have h1 : (0 : ℝ) ≤ (((m * q : ℤ) + b : ℤ) : ℝ) := by push_cast at hpos ⊢; exact hpos
    exact_mod_cast h1
  have hcast := vOf_cast_int hi
  have hr : ((vOf b m q : ℕ) : ℝ) = (((m * q : ℤ) + b : ℤ) : ℝ) := by exact_mod_cast hcast
  rw [hr]; push_cast; rfl

lemma shiftNat_vOf {b : ℤ} {m q : ℕ} (hpos : 0 ≤ ((m * q : ℕ) : ℝ) + (b : ℝ)) :
    shiftNat b (vOf b m q) = m * q := by
  have hi : (0 : ℤ) ≤ (m * q : ℤ) + b := by
    have h1 : (0 : ℝ) ≤ (((m * q : ℤ) + b : ℤ) : ℝ) := by push_cast at hpos ⊢; exact hpos
    exact_mod_cast h1
  unfold shiftNat
  rw [vOf_cast_int hi, add_sub_cancel_right]
  exact_mod_cast Int.natAbs_natCast (m * q)

lemma regroup_a (lam η : ℝ) (hη : 0 < η) (hlam : 0 < lam) (b : ℤ) (x : ℕ) (hx : 1 ≤ x)
    (hb_lt : (Int.natAbs b : ℝ) < η * (x : ℝ)) (cs : ℕ → ℝ) (G : ℕ → ℝ) (a : ℕ) (ha : 1 ≤ a)
    (haz : ∀ p ∈ a.primeFactors, (p : ℝ) < (x : ℝ) ^ lam) :
    ∑ v ∈ Icc 1 x, (if (η * (x : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ (x : ℝ)) ∧ a ∣ shiftNat b v then
        cLam lam x cs (shiftNat b v / a) * G v else 0) =
      ∑ e ∈ Icc 1 (x + Int.natAbs b), ∑ q ∈ Qset lam η b x (a * e), cs e * G (vOf b (a * e) q) := by
  have hx1 : (1 : ℝ) ≤ (x : ℝ) ^ lam := Real.one_le_rpow (by exact_mod_cast hx) hlam.le
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  symm
  simp only [Qset, Finset.sum_filter]
  rw [← Finset.sum_product']
  apply Finset.sum_bij_ne_zero (fun u _ _ => vOf b (a * u.1) u.2)
  · intro u hu hne
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hu
    by_cases hc : Nat.Prime u.2 ∧
        η * (x : ℝ) ≤ ((a * u.1 * u.2 : ℕ) : ℝ) + (b : ℝ) ∧
        ((a * u.1 * u.2 : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
        (x : ℝ) ^ lam < (u.2 : ℝ) ∧ Pplus (a * u.1) ≤ u.2
    · have hpos : (0 : ℝ) ≤ ((a * u.1 * u.2 : ℕ) : ℝ) + (b : ℝ) :=
        le_trans (by positivity) hc.2.1
      have hvR := vOf_cast_real (b := b) (m := a * u.1) (q := u.2) hpos
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have : (0 : ℝ) < (vOf b (a * u.1) u.2 : ℝ) := by
          rw [hvR]; exact lt_of_lt_of_le (by positivity) hc.2.1
        exact_mod_cast this
      · have : (vOf b (a * u.1) u.2 : ℝ) ≤ (x : ℝ) := by rw [hvR]; exact hc.2.2.1
        exact_mod_cast this
    · exact absurd (if_neg hc) hne
  · intro u hu hne w hw hne' huw
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hu hw
    have hcu : Nat.Prime u.2 ∧
        η * (x : ℝ) ≤ ((a * u.1 * u.2 : ℕ) : ℝ) + (b : ℝ) ∧
        ((a * u.1 * u.2 : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
        (x : ℝ) ^ lam < (u.2 : ℝ) ∧ Pplus (a * u.1) ≤ u.2 := by
      by_contra hc; exact hne (if_neg hc)
    have hcw : Nat.Prime w.2 ∧
        η * (x : ℝ) ≤ ((a * w.1 * w.2 : ℕ) : ℝ) + (b : ℝ) ∧
        ((a * w.1 * w.2 : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
        (x : ℝ) ^ lam < (w.2 : ℝ) ∧ Pplus (a * w.1) ≤ w.2 := by
      by_contra hc; exact hne' (if_neg hc)
    have h1 : a * u.1 * u.2 = a * w.1 * w.2 := by
      have hu_s := shiftNat_vOf (b := b) (m := a * u.1) (q := u.2) (le_trans (by positivity) hcu.2.1)
      have hw_s := shiftNat_vOf (b := b) (m := a * w.1) (q := w.2) (le_trans (by positivity) hcw.2.1)
      rw [← hu_s, ← hw_s, huw]
    have h2 : u.1 * u.2 = w.1 * w.2 := by
      rw [mul_assoc, mul_assoc] at h1; exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    have hfac : ∀ (e q : ℕ), 1 ≤ e → Pplus (a * e) ≤ q → ∀ p ∈ e.primeFactors, p ≤ q := by
      intro e q he hPq p hp
      exact le_trans (ti_le_Pplus (Nat.primeFactors_mono (Dvd.intro_left a rfl)
        (Nat.mul_ne_zero (by omega) (by omega)) hp)) hPq
    have hq : u.2 = w.2 := by
      rw [← ti_Pplus_mul_prime hcu.1 (by omega) (hfac u.1 u.2 hu.1.1 hcu.2.2.2.2),
        ← ti_Pplus_mul_prime hcw.1 (by omega) (hfac w.1 w.2 hw.1.1 hcw.2.2.2.2), h2]
    have he : u.1 = w.1 := by
      rw [hq] at h2; exact Nat.eq_of_mul_eq_mul_right hcw.1.pos h2
    exact Prod.ext he hq
  · intro v hv hne
    rw [Finset.mem_Icc] at hv
    have hc : (η * (x : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ (x : ℝ)) ∧ a ∣ shiftNat b v := by
      by_contra hc; exact hne (if_neg hc)
    rw [if_pos hc] at hne
    set n := shiftNat b v / a with hn
    have hcl : cLam lam x cs n ≠ 0 := left_ne_zero_of_mul hne
    have hG : G v ≠ 0 := right_ne_zero_of_mul hne
    unfold cLam at hcl
    have hlt : (x : ℝ) ^ lam < (Pplus n : ℝ) := by
      by_contra h; exact hcl (if_neg h)
    rw [if_pos hlt] at hcl
    have hne' : n.primeFactors.Nonempty := by
      by_contra h
      have : Pplus n = 1 := by unfold Pplus; rw [dif_neg h]
      rw [this] at hlt; push_cast at hlt; linarith
    set q := Pplus n with hqdef
    have hqmem := ti_Pplus_mem hne'
    rw [← hqdef] at hqmem
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
    have hn0 : n ≠ 0 := by intro h0; rw [h0] at hqmem; simp at hqmem
    have hnN : a * n = shiftNat b v := by rw [hn]; exact Nat.mul_div_cancel' hc.2
    set e := n / q with hedef
    have hen : e * q = n := Nat.div_mul_cancel hqn
    have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · rw [h, zero_mul] at hen; exact absurd hen.symm hn0
      · exact h
    have hbv : Int.natAbs b < v := by
      have : (Int.natAbs b : ℝ) < (v : ℝ) := lt_of_lt_of_le hb_lt hc.1.1
      exact_mod_cast this
    have hvb_nn : (0 : ℤ) ≤ (v : ℤ) - b := by
      have := Int.le_natAbs (a := b); omega
    have hsh_int : ((shiftNat b v : ℕ) : ℤ) = (v : ℤ) - b := Int.natAbs_of_nonneg hvb_nn
    have hsh_le : shiftNat b v ≤ x + Int.natAbs b := by omega
    have hnle : n ≤ x + Int.natAbs b := by
      have : n ≤ a * n := Nat.le_mul_of_pos_left n (by omega)
      omega
    have haeq : a * e * q = shiftNat b v := by rw [mul_assoc, hen, hnN]
    have hv_eq : vOf b (a * e) q = v := by
      unfold vOf
      have h1 : ((a * e : ℕ) * (q : ℕ) : ℤ) + b = (v : ℤ) := by
        have h2 : ((a * e * q : ℕ) : ℤ) = (v : ℤ) - b := by rw [haeq]; exact hsh_int
        push_cast at h2 ⊢; linarith
      rw [h1]; exact Int.toNat_natCast v
    have hcast_eq : ((a * e * q : ℕ) : ℝ) + (b : ℝ) = (v : ℝ) := by
      have h2 : ((a * e * q : ℕ) : ℤ) + b = (v : ℤ) := by rw [haeq, hsh_int]; ring
      have h3 : (((a * e * q : ℕ) : ℤ) + b : ℝ) = ((v : ℤ) : ℝ) := by exact_mod_cast h2
      push_cast at h3 ⊢; exact h3
    refine ⟨(e, q), ?_, ?_, hv_eq⟩
    · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      refine ⟨⟨he1, ?_⟩, ?_⟩
      · have : e ≤ n := by rw [← hen]; exact Nat.le_mul_of_pos_right e hqp.pos
        omega
      · have : q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqn
        omega
    · dsimp only
      have hPae : Pplus (a * e) ≤ q := by
        apply ti_Pplus_le hqp.one_lt.le
        intro p hp
        rw [Nat.primeFactors_mul (by omega) (by omega)] at hp
        rcases Finset.mem_union.mp hp with h | h
        · have h1 := haz p h
          have : (p : ℝ) < (q : ℝ) := lt_trans h1 hlt
          exact_mod_cast this.le
        · exact ti_le_Pplus (Nat.primeFactors_mono (Dvd.intro q hen) hn0 h)
      rw [if_pos ⟨hqp, by rw [hcast_eq]; exact hc.1.1, by rw [hcast_eq]; exact hc.1.2, hlt, hPae⟩,
        hv_eq]
      exact mul_ne_zero (by rw [hedef]; exact hcl) hG
  · intro u hu hne
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hu
    have hcu : Nat.Prime u.2 ∧
        η * (x : ℝ) ≤ ((a * u.1 * u.2 : ℕ) : ℝ) + (b : ℝ) ∧
        ((a * u.1 * u.2 : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
        (x : ℝ) ^ lam < (u.2 : ℝ) ∧ Pplus (a * u.1) ≤ u.2 := by
      by_contra hc; exact hne (if_neg hc)
    rw [if_pos hcu]
    have hpos : (0 : ℝ) ≤ ((a * u.1 * u.2 : ℕ) : ℝ) + (b : ℝ) :=
      le_trans (by positivity) hcu.2.1
    have hvR := vOf_cast_real (b := b) (m := a * u.1) (q := u.2) hpos
    have hsh := shiftNat_vOf (b := b) (m := a * u.1) (q := u.2) hpos
    have hfac : ∀ p ∈ u.1.primeFactors, p ≤ u.2 := by
      intro p hp
      exact le_trans (ti_le_Pplus (Nat.primeFactors_mono (Dvd.intro_left a rfl)
        (Nat.mul_ne_zero (by omega) (by omega)) hp)) hcu.2.2.2.2
    have hPP := ti_Pplus_mul_prime hcu.1 (by omega) hfac
    have hdvd : a ∣ shiftNat b (vOf b (a * u.1) u.2) := by
      rw [hsh, mul_assoc]; exact Dvd.intro _ rfl
    rw [if_pos ⟨⟨by rw [hvR]; exact hcu.2.1, by rw [hvR]; exact hcu.2.2.1⟩, hdvd⟩,
      hsh, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    unfold cLam
    rw [hPP, if_pos hcu.2.2.2.1, Nat.mul_div_cancel _ hcu.1.pos]

lemma regroup (M_A lam η : ℝ) (hη : 0 < η) (hlam : 0 < lam) (b : ℤ) (x : ℕ) (hx : 1 ≤ x)
    (hb_lt : (Int.natAbs b : ℝ) < η * (x : ℝ)) (hz : zcut x < (x : ℝ) ^ lam)
    (Aset : Finset ℕ) (hA : AdmA M_A b x Aset) (cs : ℕ → ℝ) (G : ℕ → ℝ) :
    ∑ v ∈ Icc 1 x, FvR lam η b x Aset cs v * G v =
      ∑ a ∈ Aset, ∑ e ∈ Icc 1 (x + Int.natAbs b), ∑ q ∈ Qset lam η b x (a * e),
        cs e * G (vOf b (a * e) q) := by
  have h1 : ∀ v ∈ Icc 1 x, FvR lam η b x Aset cs v * G v = ∑ a ∈ Aset,
      (if (η * (x : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ (x : ℝ)) ∧ a ∣ shiftNat b v then
        cLam lam x cs (shiftNat b v / a) * G v else 0) := by
    intro v _
    unfold FvR
    split_ifs with hI
    · rw [Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hd : a ∣ shiftNat b v
      · rw [if_pos hd, if_pos ⟨hI, hd⟩]
      · rw [if_neg hd, if_neg (fun h => hd h.2)]
    · simp only [zero_mul]; symm
      apply Finset.sum_eq_zero
      intro a _
      rw [if_neg (fun h => hI h.1)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a haA
  obtain ⟨ha1, -, -, hpa⟩ := hA.1 a haA
  exact regroup_a lam η hη hlam b x hx hb_lt cs G a ha1
    (fun p hp => lt_of_le_of_lt (hpa p hp).2 hz)

theorem T1_sub_T2_eq (M_A lam η : ℝ) (hη : 0 < η) (hlam : 0 < lam) (b : ℤ) (x : ℕ) (hx : 1 ≤ x)
    (hb_lt : (Int.natAbs b : ℝ) < η * (x : ℝ)) (hz : zcut x < (x : ℝ) ^ lam)
    (Aset : Finset ℕ) (hA : AdmA M_A b x Aset) (cs : ℕ → ℝ) :
    T1 lam η b x Aset cs - T2 lam η b x Aset cs =
      ((∑ a ∈ Aset, ∑ e ∈ Icc 1 (x + Int.natAbs b), cs e * Ssum lam η b x (a * e) : ℝ) : ℂ) := by
  rw [T1_sub_T2, regroup M_A lam η hη hlam b x hx hb_lt hz Aset hA cs]
  congr 1
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro e _
  unfold Ssum
  rw [Finset.mul_sum]

def TIPerM : Prop :=
  ∀ b : ℤ, b ≠ 0 →
  ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
  ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
  ∀ A : ℝ, 0 < A →
  ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ m : ℕ, 1 ≤ m → Nat.Coprime m (Int.natAbs b) →
    (m : ℝ) * (x : ℝ) ^ lam < 2 * (x : ℝ) →
    |Ssum lam η b x m - Sbe b m * (piLam lam η b x m : ℝ)| ≤
      C * ((x : ℝ) / (m : ℝ)) * Real.log (x : ℝ) ^ (-A) +
        C * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) / Real.sqrt (m : ℝ)

lemma sum_inv_sqrt_le (K : ℕ) : ∑ e ∈ Icc 1 K, (1 : ℝ) / Real.sqrt (e : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    set s := Real.sqrt (K : ℝ)
    set t := Real.sqrt ((K + 1 : ℕ) : ℝ)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have hss : s * s = (K : ℝ) := Real.mul_self_sqrt (by positivity)
    have htt : t * t = (K : ℝ) + 1 := by
      rw [Real.mul_self_sqrt (by positivity)]; push_cast; ring
    have h1 : 1 / t ≤ 2 * t - 2 * s := by
      rw [div_le_iff₀ ht]; nlinarith [sq_nonneg (t - s)]
    linarith

lemma sum_inv_sqrt_filter_le (N : ℕ) (Y : ℝ) (hY : 0 ≤ Y) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ e, P e → (e : ℝ) < Y) :
    ∑ e ∈ (Icc 1 N).filter P, (1 : ℝ) / Real.sqrt (e : ℝ) ≤ 2 * Real.sqrt Y := by
  have hsub : (Icc 1 N).filter P ⊆ Icc 1 (Nat.floor Y) := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_Icc] at he
    rw [Finset.mem_Icc]
    exact ⟨he.1.1, Nat.le_floor (hP e he.2).le⟩
  calc _ ≤ ∑ e ∈ Icc 1 (Nat.floor Y), (1 : ℝ) / Real.sqrt (e : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 * Real.sqrt (Nat.floor Y : ℝ) := sum_inv_sqrt_le _
    _ ≤ 2 * Real.sqrt Y := by
        gcongr; exact Nat.floor_le hY

lemma sum_inv_Icc_le (N : ℕ) : ∑ e ∈ Icc 1 N, (1 : ℝ) / (e : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

lemma Qset_empty (lam η : ℝ) (b : ℤ) (x m : ℕ) (hm : 1 ≤ m) (hb_le : Int.natAbs b ≤ x)
    (h : ¬ (m : ℝ) * (x : ℝ) ^ lam < 2 * (x : ℝ)) :
    Qset lam η b x m = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [Qset, Finset.mem_filter] at hq
  obtain ⟨-, -, -, hmq_le, hq1, -⟩ := hq
  apply h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb_neg : -(Int.natAbs b : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : -(Int.natAbs b : ℤ) ≤ b)
  have hb_x : (Int.natAbs b : ℝ) ≤ (x : ℝ) := by exact_mod_cast hb_le
  push_cast at hmq_le
  nlinarith

lemma ev_zcut_lt (lam : ℝ) (hl : 0 < lam) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → zcut x < (x : ℝ) ^ lam := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 10)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hev := (ht.eventually (gt_mem_nhds hl)).and
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hx₀ x hx
  simp only [Function.comp] at h1 h2
  have hxpos : (0 : ℝ) < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h] at h2; simp at h2
    · exact_mod_cast h
  set t := Real.log (x : ℝ)
  have hz : t ^ ((3 : ℝ) / 10) = t ^ (-(7 / 10 : ℝ)) * t := by
    rw [← Real.rpow_add_one h2.ne']; congr 1; norm_num
  unfold zcut
  rw [Real.rpow_def_of_pos hxpos, hz]
  apply Real.exp_lt_exp.mpr
  nlinarith

lemma ev_logpow' (A s : ℝ) (hs : 0 < s) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → Real.log (x : ℝ) ^ A ≤ (x : ℝ) ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop A hs).bound one_pos
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (h.and (eventually_ge_atTop (0 : ℝ)))
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp h'
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hx₀ x hx
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h2 s)] at h1
  exact le_trans (le_abs_self _) h1

theorem blk118TypeI_of_perM (hP : TIPerM) : Blk118TypeI := by
  intro M_A hMA b hb η hη hη2 lam hl hl8 A hA
  obtain ⟨C1, hC1, x1, hB⟩ := hP b hb η hη hη2 lam hl hl8 (A + 1) (by linarith)
  obtain ⟨x2, hx2⟩ := ev_logpow' A (lam / 4) (by linarith)
  obtain ⟨x3, hx3⟩ := ev_zcut_lt lam hl
  refine ⟨8 * C1 * M_A, by positivity,
    max (max (max x1 x2) (max x3 4)) (max (Nat.ceil ((Int.natAbs b : ℝ) / η) + 1) (Int.natAbs b + 1)), ?_⟩
  intro x hx Aset hAd cs hcs1 hcs2
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hx)
  have hx2' : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hx)
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hx)
  have hx4 : 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hx)
  have hxb1 : Nat.ceil ((Int.natAbs b : ℝ) / η) + 1 ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hxb2 : Int.natAbs b + 1 ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hb_lt : (Int.natAbs b : ℝ) < η * (x : ℝ) := by
    have hceil : (Int.natAbs b : ℝ) / η < (x : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil ((Int.natAbs b : ℝ) / η) < x))
    rwa [div_lt_iff₀ hη, mul_comm] at hceil
  have hb_le : Int.natAbs b ≤ x := by omega
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hL1 : 1 ≤ Real.log (x : ℝ) := by
    rw [Real.le_log_iff_exp_le hxpos]
    have : Real.exp 1 < 3 := Real.exp_one_lt_three
    have : (4 : ℝ) ≤ x := by exact_mod_cast hx4
    linarith
  have hL0 : 0 < Real.log (x : ℝ) := by linarith
  set L := Real.log (x : ℝ)
  rw [T1_sub_T2_eq M_A lam η hη hl b x (by omega) hb_lt (hx3 x hx3') Aset hAd cs, rhs118,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
  set X : ℝ := 2 * (x : ℝ) ^ (1 - lam)
  set B : ℕ → ℕ → ℝ := fun a e => C1 * ((x : ℝ) / ((a : ℝ) * (e : ℝ))) * L ^ (-(A + 1)) +
    (if ((a * e : ℕ) : ℝ) * (x : ℝ) ^ lam < 2 * (x : ℝ) then
      C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * ((1 / Real.sqrt (a : ℝ)) * (1 / Real.sqrt (e : ℝ))) else 0)
  have hterm : ∀ a ∈ Aset, ∀ e ∈ Icc 1 (x + Int.natAbs b),
      |cs e * Ssum lam η b x (a * e) - cs e * Sbe b (a * e) * (piLam lam η b x (a * e) : ℝ)| ≤ B a e := by
    intro a ha e he
    obtain ⟨ha1, -, hacop, -⟩ := hAd.1 a ha
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hB0 : 0 ≤ C1 * ((x : ℝ) / ((a : ℝ) * (e : ℝ))) * L ^ (-(A + 1)) := by positivity
    have hite0 : 0 ≤ (if ((a * e : ℕ) : ℝ) * (x : ℝ) ^ lam < 2 * (x : ℝ) then
        C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * ((1 / Real.sqrt (a : ℝ)) * (1 / Real.sqrt (e : ℝ))) else 0) := by
      split_ifs <;> positivity
    by_cases hce : cs e = 0
    · rw [hce]; simp only [zero_mul, sub_zero, abs_zero, B]; exact add_nonneg hB0 hite0
    have hecop := hcs2 e hce
    have hm1 : 1 ≤ a * e := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    rw [mul_assoc, ← mul_sub, abs_mul]
    have hcs := hcs1 e
    simp only [B]
    by_cases hsm : ((a * e : ℕ) : ℝ) * (x : ℝ) ^ lam < 2 * (x : ℝ)
    · have hb' := hB x hx1 (a * e) hm1 (Nat.coprime_mul_iff_left.mpr ⟨hacop, hecop⟩) hsm
      rw [if_pos hsm]
      have hsq : Real.sqrt ((a * e : ℕ) : ℝ) = Real.sqrt (a : ℝ) * Real.sqrt (e : ℝ) := by
        push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _
      have heq1 : C1 * ((x : ℝ) / ((a * e : ℕ) : ℝ)) * L ^ (-(A + 1)) =
          C1 * ((x : ℝ) / ((a : ℝ) * (e : ℝ))) * L ^ (-(A + 1)) := by push_cast; ring
      have heq2 : C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) / Real.sqrt ((a * e : ℕ) : ℝ) =
          C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * ((1 / Real.sqrt (a : ℝ)) * (1 / Real.sqrt (e : ℝ))) := by
        rw [hsq]; field_simp
      rw [heq1, heq2] at hb'
      have hX0 := abs_nonneg (Ssum lam η b x (a * e) - Sbe b (a * e) * (piLam lam η b x (a * e) : ℝ))
      calc |cs e| * |Ssum lam η b x (a * e) - Sbe b (a * e) * (piLam lam η b x (a * e) : ℝ)|
          ≤ 1 * |Ssum lam η b x (a * e) - Sbe b (a * e) * (piLam lam η b x (a * e) : ℝ)| :=
            mul_le_mul_of_nonneg_right hcs hX0
        _ ≤ _ := by rw [one_mul]; exact hb'
    · have hQ := Qset_empty lam η b x (a * e) hm1 hb_le hsm
      have h0 : Ssum lam η b x (a * e) - Sbe b (a * e) * (piLam lam η b x (a * e) : ℝ) = 0 := by
        rw [Ssum, ← card_Qset, hQ]; simp
      rw [h0, abs_zero, mul_zero]; exact add_nonneg hB0 hite0
  have hsumB : ∑ a ∈ Aset, ∑ e ∈ Icc 1 (x + Int.natAbs b), B a e ≤
      3 * C1 * M_A * (x : ℝ) * L ^ (-A) + 4 * C1 * M_A * (x : ℝ) ^ (1 - lam / 4) := by
    have hinvA : ∑ a ∈ Aset, (1 : ℝ) / (a : ℝ) ≤ M_A := hAd.2
    simp only [B, Finset.sum_add_distrib]
    apply add_le_add
    · have h1 : ∑ a ∈ Aset, ∑ e ∈ Icc 1 (x + Int.natAbs b), C1 * ((x : ℝ) / ((a : ℝ) * (e : ℝ))) * L ^ (-(A + 1)) =
          C1 * (x : ℝ) * L ^ (-(A + 1)) * ((∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) *
            ∑ e ∈ Icc 1 (x + Int.natAbs b), (1 : ℝ) / (e : ℝ)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _
        field_simp
      rw [h1]
      have hH := sum_inv_Icc_le (x + Int.natAbs b)
      have hlog2x : Real.log ((x + Int.natAbs b : ℕ) : ℝ) ≤ 2 * L := by
        have h1' : ((x + Int.natAbs b : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (by omega : x + Int.natAbs b ≤ 2 * x)
        have hpos' : (0 : ℝ) < ((x + Int.natAbs b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < x + Int.natAbs b)
        have hlog2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ x))
        calc Real.log ((x + Int.natAbs b : ℕ) : ℝ) ≤ Real.log (2 * (x : ℝ)) := Real.log_le_log hpos' h1'
          _ = Real.log 2 + L := Real.log_mul (by norm_num) hxpos.ne'
          _ ≤ 2 * L := by linarith
      have hE0 : 0 ≤ ∑ e ∈ Icc 1 (x + Int.natAbs b), (1 : ℝ) / (e : ℝ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hprod : (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) * ∑ e ∈ Icc 1 (x + Int.natAbs b), (1 : ℝ) / (e : ℝ) ≤
          M_A * (3 * L) := by
        calc _ ≤ M_A * (1 + Real.log ((x + Int.natAbs b : ℕ) : ℝ)) :=
              mul_le_mul hinvA hH hE0 (by linarith)
          _ ≤ M_A * (3 * L) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hLA : L ^ (-(A + 1)) * L = L ^ (-A) := by
        rw [← Real.rpow_add_one hL0.ne']; ring_nf
      have hc0 : 0 ≤ C1 * (x : ℝ) * L ^ (-(A + 1)) := by positivity
      calc C1 * (x : ℝ) * L ^ (-(A + 1)) * ((∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) *
            ∑ e ∈ Icc 1 (x + Int.natAbs b), (1 : ℝ) / (e : ℝ))
          ≤ C1 * (x : ℝ) * L ^ (-(A + 1)) * (M_A * (3 * L)) :=
              mul_le_mul_of_nonneg_left hprod hc0
        _ = 3 * C1 * M_A * (x : ℝ) * (L ^ (-(A + 1)) * L) := by ring
        _ = 3 * C1 * M_A * (x : ℝ) * L ^ (-A) := by rw [hLA]
    · have hinner : ∀ a ∈ Aset, ∑ e ∈ Icc 1 (x + Int.natAbs b),
          (if ((a * e : ℕ) : ℝ) * (x : ℝ) ^ lam < 2 * (x : ℝ) then
            C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * ((1 / Real.sqrt (a : ℝ)) * (1 / Real.sqrt (e : ℝ))) else 0)
          ≤ 2 * C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * Real.sqrt X * ((1 : ℝ) / (a : ℝ)) := by
        intro a ha
        obtain ⟨ha1, -⟩ := hAd.1 a ha
        have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
        rw [← Finset.sum_filter]
        have hY : ∀ e, ((a * e : ℕ) : ℝ) * (x : ℝ) ^ lam < 2 * (x : ℝ) → (e : ℝ) < X / a := by
          intro e he
          have hxl : (0 : ℝ) < (x : ℝ) ^ lam := Real.rpow_pos_of_pos hxpos lam
          rw [lt_div_iff₀ hapos]
          have hXe : X * (x : ℝ) ^ lam = 2 * (x : ℝ) := by
            dsimp only [X]; rw [mul_assoc, ← Real.rpow_add hxpos]; simp
          push_cast at he
          nlinarith
        have hs := sum_inv_sqrt_filter_le (x + Int.natAbs b) (X / a) (by positivity) _ hY
        have hsq : Real.sqrt (X / a) = Real.sqrt X / Real.sqrt a := Real.sqrt_div' X hapos.le
        have hsa : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = a := Real.mul_self_sqrt hapos.le
        have hsa0 : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr hapos
        have hc0 : 0 ≤ C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * (1 / Real.sqrt (a : ℝ)) := by positivity
        have hmul : ∀ e : ℕ, C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * ((1 / Real.sqrt (a : ℝ)) * (1 / Real.sqrt (e : ℝ))) =
            C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * (1 / Real.sqrt (a : ℝ)) * (1 / Real.sqrt (e : ℝ)) := by
          intro e; ring
        rw [Finset.sum_congr rfl (fun e _ => hmul e), ← Finset.mul_sum]
        calc C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * (1 / Real.sqrt (a : ℝ)) *
              ∑ e ∈ (Icc 1 (x + Int.natAbs b)).filter
                (fun e => ((a * e : ℕ) : ℝ) * (x : ℝ) ^ lam < 2 * (x : ℝ)), 1 / Real.sqrt (e : ℝ)
            ≤ C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * (1 / Real.sqrt (a : ℝ)) * (2 * Real.sqrt (X / a)) :=
              mul_le_mul_of_nonneg_left hs hc0
          _ = 2 * C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * Real.sqrt X * ((1 : ℝ) / (a : ℝ)) := by
              have h1a : (1 : ℝ) / (a : ℝ) = 1 / (Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ)) := by rw [hsa]
              rw [hsq, h1a]; field_simp
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hsqX : Real.sqrt X ≤ 2 * (x : ℝ) ^ ((1 - lam) / 2) := by
        dsimp only [X]
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((x : ℝ) ^ (1 - lam)), ← Real.rpow_mul hxpos.le]
        have heq : (1 - lam) * (1 / 2 : ℝ) = (1 - lam) / 2 := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hsq2 (by positivity)
      calc _ ≤ ∑ a ∈ Aset, 2 * C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * Real.sqrt X * ((1 : ℝ) / (a : ℝ)) :=
            Finset.sum_le_sum hinner
        _ = 2 * C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * Real.sqrt X * ∑ a ∈ Aset, (1 : ℝ) / (a : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ 2 * C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * Real.sqrt X * M_A :=
            mul_le_mul_of_nonneg_left hinvA (by positivity)
        _ ≤ 2 * C1 * (x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * (2 * (x : ℝ) ^ ((1 - lam) / 2)) * M_A := by
            gcongr
        _ = 4 * C1 * M_A * ((x : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) * (x : ℝ) ^ ((1 - lam) / 2)) := by ring
        _ = 4 * C1 * M_A * (x : ℝ) ^ (1 - lam / 4) := by
            rw [← Real.rpow_add hxpos]; congr 2; ring
  have hpow : (x : ℝ) ^ (1 - lam / 4) ≤ (x : ℝ) * L ^ (-A) := by
    have h := hx2 x hx2'
    rw [sub_eq_add_neg, Real.rpow_add hxpos, Real.rpow_one, Real.rpow_neg hxpos.le,
      Real.rpow_neg hL0.le]
    apply mul_le_mul_of_nonneg_left _ hxpos.le
    exact inv_anti₀ (Real.rpow_pos_of_pos hL0 A) h
  calc |∑ a ∈ Aset, (∑ e ∈ Icc 1 (x + Int.natAbs b), cs e * Ssum lam η b x (a * e) -
          ∑ d ∈ Icc 1 (x + Int.natAbs b), cs d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ))|
      ≤ ∑ a ∈ Aset, ∑ e ∈ Icc 1 (x + Int.natAbs b), B a e := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a ha => ?_)
        rw [← Finset.sum_sub_distrib]
        exact le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun e he => hterm a ha e he)
    _ ≤ 3 * C1 * M_A * (x : ℝ) * L ^ (-A) + 4 * C1 * M_A * (x : ℝ) ^ (1 - lam / 4) := hsumB
    _ ≤ 8 * C1 * M_A * (x : ℝ) * L ^ (-A) := by
        have hpos : 0 ≤ C1 * M_A := by positivity
        have hxL_nn : 0 ≤ (x : ℝ) * L ^ (-A) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hpow hpos
        nlinarith

def feT (b : ℤ) (x m d : ℕ) : ℝ :=
  if Nat.Coprime d (m * Int.natAbs b) then nuz x d / (Nat.totient d : ℝ) else 0

def Vz (b : ℤ) (x m : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (Nat.floor (zcut x) + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ m * Int.natAbs b),
    (1 - 1 / ((p : ℝ) - 1))

def Dm (lam : ℝ) (b : ℤ) (x m : ℕ) (y : ℝ) : ℝ :=
  (∑ d ∈ Icc 1 (Ucut lam x), feT b x m d * (y - Real.log (d : ℝ))) -
  ∑ d ∈ Icc 1 (Ucut lam x), ∑ l ∈ Icc 1 (Ucut lam x),
    (if Nat.Coprime (d * l) (m * Int.natAbs b) then
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
        Rr (zcut x) (d * l) / (Nat.totient (d * l) : ℝ) else 0)

def TIMain : Prop :=
  ∀ b : ℤ, b ≠ 0 →
  ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
  ∀ A : ℝ, 0 < A →
  ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ m : ℕ, 1 ≤ m →
    Nat.Coprime m (Int.natAbs b) → m ≤ 2 * x →
    ∀ y : ℝ, 0 ≤ y → y ≤ Real.log (x : ℝ) →
      |Vz b x m * Dm lam b x m y - Sbe b m| ≤ C * Real.log (x : ℝ) ^ (-A)

end

end KcSatheShift

end

-- Source: KcOmegaSatheShift.Prop118TypeIAux by whyself.
section
namespace KcSatheShift

noncomputable section

open Finset
open scoped BigOperators Classical

def residShift (b : ℤ) (m k : ℕ) : ℕ := ((-(b : ZMod k) * (m : ZMod k)⁻¹ : ZMod k)).val

lemma dvd_vOf_iff_mod (b : ℤ) (m k q : ℕ) (hk : 1 ≤ k) (hmk : Nat.Coprime m k)
    (hpos : 0 ≤ (m * q : ℤ) + b) :
    k ∣ vOf b m q ↔ Nat.mod q k = Nat.mod (residShift b m k) k := by
  haveI : NeZero k := ⟨by omega⟩
  have hcast : (Nat.mod q k = Nat.mod (residShift b m k) k) ↔
      (q : ZMod k) = ((residShift b m k : ℕ) : ZMod k) :=
    (ZMod.natCast_eq_natCast_iff' q (residShift b m k) k).symm
  have hdvd_iff : k ∣ vOf b m q ↔ (k : ℤ) ∣ (m * q : ℤ) + b := by
    rw [← Int.natCast_dvd_natCast, vOf_cast_int hpos]
  rw [hdvd_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hcast,
    residShift, ZMod.natCast_zmod_val]
  push_cast
  have hinv : (m : ZMod k) * (m : ZMod k)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one m hmk
  constructor
  · intro h
    have h1 : (m : ZMod k) * (q : ZMod k) = -(b : ZMod k) := eq_neg_of_add_eq_zero_left h
    calc (q : ZMod k) = (m : ZMod k) * (q : ZMod k) * (m : ZMod k)⁻¹ := by
          rw [mul_comm (m : ZMod k) (q : ZMod k), mul_assoc, hinv, mul_one]
      _ = -(b : ZMod k) * (m : ZMod k)⁻¹ := by rw [h1]
  · intro h
    rw [h]
    calc (m : ZMod k) * (-(b : ZMod k) * (m : ZMod k)⁻¹) + (b : ZMod k)
        = -(b : ZMod k) * ((m : ZMod k) * (m : ZMod k)⁻¹) + (b : ZMod k) := by ring
      _ = 0 := by rw [hinv]; ring

lemma residShift_coprime (b : ℤ) (m k : ℕ) (hk : 1 ≤ k) (hmk : Nat.Coprime m k)
    (hbk : Nat.Coprime (Int.natAbs b) k) :
    Nat.Coprime (residShift b m k) k := by
  haveI : NeZero k := ⟨by omega⟩
  set ub : (ZMod k)ˣ :=
    if 0 ≤ b then -(ZMod.unitOfCoprime (Int.natAbs b) hbk) else ZMod.unitOfCoprime (Int.natAbs b) hbk
  set u : (ZMod k)ˣ := ub * (ZMod.unitOfCoprime m hmk)⁻¹
  have hub : (ub : ZMod k) = -(b : ZMod k) := by
    dsimp only [ub]
    split_ifs with hb0
    · rw [Units.val_neg, ZMod.coe_unitOfCoprime]
      have h1 : ((Int.natAbs b : ℕ) : ℤ) = b := Int.natAbs_of_nonneg hb0
      have h2 : ((Int.natAbs b : ℕ) : ZMod k) = (b : ZMod k) := by
        rw [← Int.cast_natCast, h1]
      rw [h2]
    · rw [ZMod.coe_unitOfCoprime]
      have h1 : ((Int.natAbs b : ℕ) : ℤ) = -b := Int.ofNat_natAbs_of_nonpos (by omega)
      have h2 : ((Int.natAbs b : ℕ) : ZMod k) = -(b : ZMod k) := by
        rw [← Int.cast_natCast, h1, Int.cast_neg]
      exact h2
  have h : (-(b : ZMod k) * (m : ZMod k)⁻¹) = (u : ZMod k) := by
    rw [Units.val_mul, ← ZMod.inv_coe_unit, hub, ZMod.coe_unitOfCoprime]
  unfold residShift
  rw [h]
  exact ZMod.val_coe_unit_coprime u

lemma card_mod_le (Y k r : ℕ) (hk : 1 ≤ k) :
    (((Finset.Ioc 0 Y).filter (fun q => Nat.mod q k = r)).card : ℝ) ≤ (Y : ℝ) / k + 1 := by
  have h1 : ((Finset.Ioc 0 Y).filter (fun q => Nat.mod q k = r)).card ≤
      (Finset.range (Y / k + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun q => q / k)
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hq
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hq.1.2)
    · intro q hq q' hq' hqq
      rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
      simp only at hqq
      have e1 : k * (q / k) + Nat.mod q k = q := Nat.div_add_mod q k
      have e2 : k * (q' / k) + Nat.mod q' k = q' := Nat.div_add_mod q' k
      have h3 : Nat.mod q k = Nat.mod q' k := by
        have a : Nat.mod q k = r := hq.2
        have c : Nat.mod q' k = r := hq'.2
        omega
      rw [← e1, ← e2, hqq, h3]
  rw [Finset.card_range] at h1
  have h2 : ((Y / k : ℕ) : ℝ) ≤ (Y : ℝ) / k := Nat.cast_div_le
  calc (((Finset.Ioc 0 Y).filter (fun q => Nat.mod q k = r)).card : ℝ) ≤ ((Y / k + 1 : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ _ := by push_cast; linarith

lemma two_pow_card_le (d : ℕ) (hd : d ≠ 0) : 2 ^ d.primeFactors.card ≤ d := by
  calc 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ d.primeFactors, p := by
        apply Finset.prod_le_prod'
        intro p hp; exact (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd d)

lemma card_primeFactors_le_log (d : ℕ) (hd : d ≠ 0) :
    (d.primeFactors.card : ℝ) ≤ 2 * Real.log (d : ℝ) := by
  have h := two_pow_card_le d hd
  have h1 : ((2 : ℝ)) ^ d.primeFactors.card ≤ (d : ℝ) := by exact_mod_cast h
  have h2 : (d.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (d : ℝ) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h0 : (0 : ℝ) ≤ d.primeFactors.card := Nat.cast_nonneg _
  nlinarith

lemma one_sub_sum_le_prod (S : Finset ℕ) (a : ℕ → ℝ) (h : ∀ p ∈ S, 0 ≤ a p ∧ a p ≤ 1) :
    1 - ∑ p ∈ S, a p ≤ ∏ p ∈ S, (1 - a p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hc ih =>
    rw [Finset.sum_insert hc, Finset.prod_insert hc]
    have hS : ∀ p ∈ S, 0 ≤ a p ∧ a p ≤ 1 := fun p hp => h p (Finset.mem_insert_of_mem hp)
    have ih' := ih hS
    obtain ⟨h0, h1⟩ := h c (Finset.mem_insert_self c S)
    have hP0 : 0 ≤ ∏ p ∈ S, (1 - a p) := Finset.prod_nonneg (fun p hp => by linarith [(hS p hp).2])
    have hsum0 : 0 ≤ ∑ p ∈ S, a p := Finset.sum_nonneg (fun p hp => (hS p hp).1)
    nlinarith [mul_le_mul_of_nonneg_left ih' (show (0 : ℝ) ≤ 1 - a c by linarith), mul_nonneg h0 hsum0]

lemma le_two_mul_totient (z : ℝ) (hz : 0 < z) (d : ℕ) (hd : d ≠ 0)
    (hr : ∀ p ∈ d.primeFactors, z < (p : ℝ)) (hω : (d.primeFactors.card : ℝ) ≤ z / 2) :
    (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) := by
  have hid := Nat.totient_mul_prod_primeFactors d
  have hpos : ∀ p ∈ d.primeFactors, (0 : ℝ) < p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hcast : (Nat.totient d : ℝ) * ∏ p ∈ d.primeFactors, (p : ℝ) =
      (d : ℝ) * ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hid
    push_cast at this
    rw [this]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hPpos : 0 < ∏ p ∈ d.primeFactors, (p : ℝ) := Finset.prod_pos hpos
  have hratio : ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) =
      (∏ p ∈ d.primeFactors, (p : ℝ)) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp; field_simp [(hpos p hp).ne']
  have hφ : (Nat.totient d : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [hratio] at hcast
    exact mul_right_cancel₀ hPpos.ne' (by rw [hcast]; ring :
      (Nat.totient d : ℝ) * ∏ p ∈ d.primeFactors, (p : ℝ) =
      ((d : ℝ) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))) * ∏ p ∈ d.primeFactors, (p : ℝ))
  have hsum : ∑ p ∈ d.primeFactors, (1 / (p : ℝ)) ≤ (d.primeFactors.card : ℝ) / z := by
    calc ∑ p ∈ d.primeFactors, (1 / (p : ℝ)) ≤ ∑ _p ∈ d.primeFactors, (1 / z) := by
          apply Finset.sum_le_sum
          intro p hp
          exact one_div_le_one_div_of_le hz (hr p hp).le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hprod := one_sub_sum_le_prod d.primeFactors (fun p => 1 / (p : ℝ)) (by
    intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact h1⟩)
  have hhalf : (1 : ℝ) / 2 ≤ ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
    have : (d.primeFactors.card : ℝ) / z ≤ 1 / 2 := by
      rw [div_le_iff₀ hz]; linarith
    linarith
  rw [hφ]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

lemma Qset_interval (lam η : ℝ) (hlam : 0 < lam) (b : ℤ) (x m : ℕ)
    (hx : 1 ≤ x) (hb_le : Int.natAbs b ≤ x) :
    ∃ Y1 Y2 : ℕ, 1 ≤ Y1 ∧ Y2 ≤ x + Int.natAbs b ∧
      Qset lam η b x m = (Finset.Ioc Y1 Y2).filter Nat.Prime ∧
      ∀ q, Y1 < q → q ≤ Y2 →
        η * (x : ℝ) ≤ ((m * q : ℕ) : ℝ) + (b : ℝ) ∧
        ((m * q : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
        (x : ℝ) ^ lam < (q : ℝ) := by
  set Lo : ℕ → Prop := fun q =>
    (x : ℝ) ^ lam < (q : ℝ) ∧ Pplus m ≤ q ∧ η * (x : ℝ) ≤ ((m * q : ℕ) : ℝ) + (b : ℝ)
  set Up : ℕ → Prop := fun q =>
    ((m * q : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧ q ≤ x + Int.natAbs b
  have hxl : (1 : ℝ) ≤ (x : ℝ) ^ lam := Real.one_le_rpow (by exact_mod_cast hx) hlam.le
  have hLo_mono : ∀ q q', q ≤ q' → Lo q → Lo q' := by
    intro q q' hqq ⟨h1, h2, h3⟩
    refine ⟨lt_of_lt_of_le h1 (by exact_mod_cast hqq), le_trans h2 hqq, le_trans h3 ?_⟩
    have hm : ((m * q : ℕ) : ℝ) ≤ ((m * q' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left m hqq
    linarith
  have hUp_anti : ∀ q q', q' ≤ q → Up q → Up q' := by
    intro q q' hqq ⟨h1, h2⟩
    refine ⟨le_trans ?_ h1, le_trans hqq h2⟩
    have hm : ((m * q' : ℕ) : ℝ) ≤ ((m * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left m hqq
    linarith
  set SL := (Finset.range (x + Int.natAbs b + 1)).filter (fun q => ¬ Lo q)
  set SU := (Finset.range (x + Int.natAbs b + 1)).filter Up
  have h1L : 1 ∈ SL := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun h => ?_⟩
    have := h.1; push_cast at this; linarith
  have h0U : 0 ∈ SU := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_, Nat.zero_le _⟩
    simp only [mul_zero, Nat.cast_zero, zero_add]
    have h1 : (b : ℝ) ≤ (Int.natAbs b : ℝ) := by
      have hb1 : b ≤ ((Int.natAbs b : ℕ) : ℤ) := by omega
      have hb2 : (b : ℝ) ≤ (((Int.natAbs b : ℕ) : ℤ) : ℝ) := Int.cast_le.mpr hb1
      simpa only [Int.cast_natCast] using hb2
    have h2 : (Int.natAbs b : ℝ) ≤ (x : ℝ) := by exact_mod_cast hb_le
    linarith
  refine ⟨SL.sup id, SU.sup id, Finset.le_sup (f := id) h1L, ?_, ?_, ?_⟩
  · apply Finset.sup_le
    intro q hq
    rw [Finset.mem_filter, Finset.mem_range] at hq
    exact Nat.lt_succ_iff.mp hq.1
  · obtain ⟨qL, hqL, hqLe⟩ := Finset.exists_mem_eq_sup SL ⟨1, h1L⟩ id
    obtain ⟨qU, hqU, hqUe⟩ := Finset.exists_mem_eq_sup SU ⟨0, h0U⟩ id
    ext q
    rw [Qset, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, hqLe, hqUe]
    simp only [id]
    constructor
    · rintro ⟨hqN, hp, hI1, hI2, hlq, hPq⟩
      refine ⟨⟨?_, ?_⟩, hp⟩
      · by_contra hle
        push Not at hle
        have hL : Lo q := ⟨hlq, hPq, hI1⟩
        exact (Finset.mem_filter.mp hqL).2 (hLo_mono q qL hle hL)
      · have hU : Up q := ⟨hI2, by omega⟩
        have : q ∈ SU := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqN, hU⟩
        have := Finset.le_sup (f := id) this
        rw [hqUe] at this; exact this
    · rintro ⟨⟨hq1, hq2⟩, hp⟩
      have hU : Up q := hUp_anti qU q hq2 (Finset.mem_filter.mp hqU).2
      have hqN : q < x + Int.natAbs b + 1 := by have := hU.2; omega
      have hL : Lo q := by
        by_contra hnL
        have : q ∈ SL := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqN, hnL⟩
        have := Finset.le_sup (f := id) this
        rw [hqLe] at this; simp only [id] at this; omega
      exact ⟨hqN, hp, hL.2.2, hU.1, hL.1, hL.2.1⟩
  · intro q hq1 hq2
    obtain ⟨qL, hqL, hqLe⟩ := Finset.exists_mem_eq_sup SL ⟨1, h1L⟩ id
    obtain ⟨qU, hqU, hqUe⟩ := Finset.exists_mem_eq_sup SU ⟨0, h0U⟩ id
    rw [hqUe] at hq2; rw [hqLe] at hq1
    simp only [id] at hq1 hq2
    have hU : Up q := hUp_anti qU q hq2 (Finset.mem_filter.mp hqU).2
    have hqN : q < x + Int.natAbs b + 1 := by have := hU.2; omega
    have hL : Lo q := by
      by_contra hnL
      have : q ∈ SL := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqN, hnL⟩
      have := Finset.le_sup (f := id) this
      rw [hqLe] at this; simp only [id] at this; omega
    exact ⟨hL.2.2, hU.1, hL.1⟩

end

end KcSatheShift

end
