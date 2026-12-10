import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P005
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P034

/- Original component Conjectures.Goldbach.KcOmegaSatheTarget.TypeIRed.
Source SHA256 fe237a5d5f469189bf24aaa45ab3865ce5fda0f86849c6b0123606e236f1806e; Git blob ddcd1d23d807b52343cd7d3b8fd9106e39f36ecf.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Type I part of Proposition 11.8: regrouping (KOT)

`T1 - T2` is rewritten as a sum over the pairs `(a, e)` and the primes `q` of `Qset (a e)`
(the set counted by `piLam`) of `Rr z (N - a e q) * wV (N - a e q)`.
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

/-- `R_z` as a real function -/
def Rr (z : ℝ) (n : ℕ) : ℝ := if ∀ p ∈ n.primeFactors, z < (p:ℝ) then 1 else 0

/-- the Type I kernel `w(v)` -/
def wV (lam : ℝ) (N v : ℕ) : ℝ :=
  (∑ d ∈ Icc 1 (Ucut lam N),
      (if d ∣ v then (ArithmeticFunction.moebius d : ℝ) * Real.log ((v / d : ℕ) : ℝ) else 0)) -
  ∑ d ∈ Icc 1 (Ucut lam N), ∑ l ∈ Icc 1 (Ucut lam N),
      (if d * l ∣ v then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l
        else 0)

/-- the set counted by `piLam` -/
def Qset (lam η : ℝ) (N m : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun q => Nat.Prime q ∧ m * q < N ∧
    η * (N:ℝ) ≤ ((N - m * q : ℕ) : ℝ) ∧ ((N - m * q : ℕ) : ℝ) ≤ (1 - η) * (N:ℝ) ∧
    (N:ℝ) ^ lam < (q:ℝ) ∧ Pplus m ≤ q)

lemma card_Qset (lam η : ℝ) (N m : ℕ) : (Qset lam η N m).card = piLam lam η N m := rfl

/-- the sum of the Type I kernel over `v = N - m q`, `q ∈ Qset m` -/
def Ssum (ζ lam η : ℝ) (N m : ℕ) : ℝ :=
  ∑ q ∈ Qset lam η N m, Rr (zcut ζ N) (N - m * q) * wV lam N (N - m * q)

/-- real form of `Fv` -/
def FvR (lam η : ℝ) (N : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) (v : ℕ) : ℝ :=
  if η * (N:ℝ) ≤ (v:ℝ) ∧ (v:ℝ) ≤ (1 - η) * (N:ℝ) then
    ∑ a ∈ Aset.filter (fun a => a ∣ N - v), cLam lam N cs ((N - v) / a)
  else 0

lemma Fv_eq (lam η : ℝ) (N : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) (v : ℕ) :
    Fv lam η N Aset cs v = ((FvR lam η N Aset cs v : ℝ) : ℂ) := by
  unfold Fv FvR; split_ifs <;> simp

lemma Rzf_eq (z : ℝ) (n : ℕ) : Rzf z n = ((Rr z n : ℝ) : ℂ) := by
  unfold Rzf Rr; split_ifs <;> simp

lemma Rr_mul (z : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Rr z a * Rr z b = Rr z (a * b) := by
  unfold Rr
  rw [Nat.primeFactors_mul ha hb]
  by_cases h1 : ∀ p ∈ a.primeFactors, z < (p:ℝ) <;>
  by_cases h2 : ∀ p ∈ b.primeFactors, z < (p:ℝ)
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

lemma FvR_eq_zero_of_lt (lam η : ℝ) (hη : 0 ≤ η) (N : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ)
    (v : ℕ) (hv : N < v) : FvR lam η N Aset cs v = 0 := by
  unfold FvR
  rw [if_neg]
  rintro ⟨_, h2⟩
  have : (N:ℝ) < v := by exact_mod_cast hv
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- reindexing `g ↦ k g` -/
lemma sum_reindex_mul (N k : ℕ) (hk : 1 ≤ k) (F H : ℕ → ℝ) (hF : ∀ v, N < v → F v = 0) :
    ∑ g ∈ Icc 1 N, H g * F (k * g) =
      ∑ v ∈ Icc 1 N, (if k ∣ v then H (v / k) * F v else 0) := by
  rw [← Finset.sum_filter]
  have h1 : ∑ g ∈ Icc 1 N, H g * F (k * g) =
      ∑ g ∈ (Icc 1 N).filter (fun g => k * g ≤ N), H g * F (k * g) := by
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

/-- `T1` in real form, regrouped by `v = d g` -/
lemma T1_eq (ζ lam η : ℝ) (hη : 0 ≤ η) (N : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) :
    T1 ζ lam η N Aset cs = ((∑ v ∈ Icc 1 N, FvR lam η N Aset cs v * (Rr (zcut ζ N) v *
      ∑ d ∈ Icc 1 (Ucut lam N),
        (if d ∣ v then (ArithmeticFunction.moebius d : ℝ) * Real.log ((v / d : ℕ) : ℝ) else 0)) : ℝ)
      : ℂ) := by
  set z := zcut ζ N
  set F := FvR lam η N Aset cs
  have hF : ∀ v, N < v → F v = 0 := fun v hv => FvR_eq_zero_of_lt lam η hη N Aset cs v hv
  have h1 : T1 ζ lam η N Aset cs = ((∑ d ∈ Icc 1 (Ucut lam N), ∑ g ∈ Icc 1 N,
      ((ArithmeticFunction.moebius d : ℝ) * Rr z d * Rr z g * Real.log (g:ℝ)) * F (d * g) : ℝ) : ℂ) := by
    simp only [T1, Rzf_eq, Fv_eq]; push_cast; rfl
  rw [h1]
  congr 1
  have h2 : ∀ d ∈ Icc 1 (Ucut lam N), ∑ g ∈ Icc 1 N,
      ((ArithmeticFunction.moebius d : ℝ) * Rr z d * Rr z g * Real.log (g:ℝ)) * F (d * g) =
      ∑ v ∈ Icc 1 N, (if d ∣ v then F v * (Rr z v *
        ((ArithmeticFunction.moebius d : ℝ) * Real.log ((v / d : ℕ) : ℝ))) else 0) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [sum_reindex_mul N d hd1 F _ hF]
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

/-- `T2` in real form, regrouped by `v = d l g` -/
lemma T2_eq (ζ lam η : ℝ) (hη : 0 ≤ η) (N : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) :
    T2 ζ lam η N Aset cs = ((∑ v ∈ Icc 1 N, FvR lam η N Aset cs v * (Rr (zcut ζ N) v *
      ∑ d ∈ Icc 1 (Ucut lam N), ∑ l ∈ Icc 1 (Ucut lam N),
        (if d * l ∣ v then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l
          else 0)) : ℝ) : ℂ) := by
  set z := zcut ζ N
  set F := FvR lam η N Aset cs
  have hF : ∀ v, N < v → F v = 0 := fun v hv => FvR_eq_zero_of_lt lam η hη N Aset cs v hv
  have h1 : T2 ζ lam η N Aset cs = ((∑ d ∈ Icc 1 (Ucut lam N), ∑ l ∈ Icc 1 (Ucut lam N),
      ∑ g ∈ Icc 1 N, ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
        Rr z (d * l) * Rr z g) * F (d * l * g) : ℝ) : ℂ) := by
    simp only [T2, Rzf_eq, Fv_eq]; push_cast; rfl
  rw [h1]
  congr 1
  have h2 : ∀ d ∈ Icc 1 (Ucut lam N), ∀ l ∈ Icc 1 (Ucut lam N), ∑ g ∈ Icc 1 N,
      ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
        Rr z (d * l) * Rr z g) * F (d * l * g) =
      ∑ v ∈ Icc 1 N, (if d * l ∣ v then F v * (Rr z v *
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l)) else 0) := by
    intro d hd l hl
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hk : 1 ≤ d * l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    rw [sum_reindex_mul N (d * l) hk F _ hF]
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

lemma T1_sub_T2 (ζ lam η : ℝ) (hη : 0 ≤ η) (N : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) :
    T1 ζ lam η N Aset cs - T2 ζ lam η N Aset cs = ((∑ v ∈ Icc 1 N,
      FvR lam η N Aset cs v * (Rr (zcut ζ N) v * wV lam N v) : ℝ) : ℂ) := by
  rw [T1_eq ζ lam η hη, T2_eq ζ lam η hη, ← Complex.ofReal_sub, ← Finset.sum_sub_distrib]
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

/-- the per-`a` regrouping of `F` -/
lemma regroup_a (lam η : ℝ) (hη : 0 < η) (hlam : 0 < lam) (N : ℕ) (hN : 1 ≤ N) (cs : ℕ → ℝ)
    (G : ℕ → ℝ) (a : ℕ) (ha : 1 ≤ a) (haz : ∀ p ∈ a.primeFactors, (p:ℝ) < (N:ℝ) ^ lam) :
    ∑ v ∈ Icc 1 N, (if (η * (N:ℝ) ≤ (v:ℝ) ∧ (v:ℝ) ≤ (1 - η) * (N:ℝ)) ∧ a ∣ N - v then
        cLam lam N cs ((N - v) / a) * G v else 0) =
      ∑ e ∈ Icc 1 N, ∑ q ∈ Qset lam η N (a * e), cs e * G (N - a * e * q) := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) ^ lam := Real.one_le_rpow (by exact_mod_cast hN) hlam.le
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  symm
  simp only [Qset, Finset.sum_filter]
  rw [← Finset.sum_product']
  apply Finset.sum_bij_ne_zero (fun x _ _ => N - a * x.1 * x.2)
  · intro x hx hne
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx
    by_cases hc : Nat.Prime x.2 ∧ a * x.1 * x.2 < N ∧
        η * (N:ℝ) ≤ ((N - a * x.1 * x.2 : ℕ) : ℝ) ∧ ((N - a * x.1 * x.2 : ℕ) : ℝ) ≤ (1 - η) * (N:ℝ) ∧
        (N:ℝ) ^ lam < (x.2:ℝ) ∧ Pplus (a * x.1) ≤ x.2
    · refine Finset.mem_Icc.mpr ⟨?_, Nat.sub_le _ _⟩
      have : (0:ℝ) < ((N - a * x.1 * x.2 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hc.2.2.1
      exact_mod_cast this
    · exact absurd (if_neg hc) hne
  · intro x hx hne y hy hne' hxy
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx hy
    have hcx : Nat.Prime x.2 ∧ a * x.1 * x.2 < N ∧
        η * (N:ℝ) ≤ ((N - a * x.1 * x.2 : ℕ) : ℝ) ∧ ((N - a * x.1 * x.2 : ℕ) : ℝ) ≤ (1 - η) * (N:ℝ) ∧
        (N:ℝ) ^ lam < (x.2:ℝ) ∧ Pplus (a * x.1) ≤ x.2 := by
      by_contra hc; exact hne (if_neg hc)
    have hcy : Nat.Prime y.2 ∧ a * y.1 * y.2 < N ∧
        η * (N:ℝ) ≤ ((N - a * y.1 * y.2 : ℕ) : ℝ) ∧ ((N - a * y.1 * y.2 : ℕ) : ℝ) ≤ (1 - η) * (N:ℝ) ∧
        (N:ℝ) ^ lam < (y.2:ℝ) ∧ Pplus (a * y.1) ≤ y.2 := by
      by_contra hc; exact hne' (if_neg hc)
    have h1 : a * x.1 * x.2 = a * y.1 * y.2 := by
      have := hxy; omega
    have h2 : x.1 * x.2 = y.1 * y.2 := by
      rw [mul_assoc, mul_assoc] at h1; exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    have hfac : ∀ (e q : ℕ), 1 ≤ e → Pplus (a * e) ≤ q → ∀ p ∈ e.primeFactors, p ≤ q := by
      intro e q he hPq p hp
      exact le_trans (ti_le_Pplus (Nat.primeFactors_mono (Dvd.intro_left a rfl)
        (Nat.mul_ne_zero (by omega) (by omega)) hp)) hPq
    have hq : x.2 = y.2 := by
      rw [← ti_Pplus_mul_prime hcx.1 (by omega) (hfac x.1 x.2 hx.1.1 hcx.2.2.2.2.2),
        ← ti_Pplus_mul_prime hcy.1 (by omega) (hfac y.1 y.2 hy.1.1 hcy.2.2.2.2.2), h2]
    have he : x.1 = y.1 := by
      rw [hq] at h2; exact Nat.eq_of_mul_eq_mul_right hcy.1.pos h2
    exact Prod.ext he hq
  · intro v hv hne
    rw [Finset.mem_Icc] at hv
    have hc : (η * (N:ℝ) ≤ (v:ℝ) ∧ (v:ℝ) ≤ (1 - η) * (N:ℝ)) ∧ a ∣ N - v := by
      by_contra hc; exact hne (if_neg hc)
    rw [if_pos hc] at hne
    set n := (N - v) / a with hn
    have hcl : cLam lam N cs n ≠ 0 := left_ne_zero_of_mul hne
    have hG : G v ≠ 0 := right_ne_zero_of_mul hne
    unfold cLam at hcl
    have hlt : (N:ℝ) ^ lam < (Pplus n : ℝ) := by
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
    have hnN : a * n = N - v := by rw [hn]; exact Nat.mul_div_cancel' hc.2
    set e := n / q with hedef
    have hen : e * q = n := Nat.div_mul_cancel hqn
    have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · rw [h, zero_mul] at hen; exact absurd hen.symm hn0
      · exact h
    have hnle : n ≤ N := by
      have : n ≤ a * n := Nat.le_mul_of_pos_left n (by omega)
      omega
    have haeq : a * e * q = N - v := by rw [mul_assoc, hen, hnN]
    refine ⟨(e, q), ?_, ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      refine ⟨⟨he1, ?_⟩, ?_⟩
      · have : e ≤ n := by rw [← hen]; exact Nat.le_mul_of_pos_right e hqp.pos
        omega
      · have : q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqn
        omega
    · dsimp only
      have hsub : N - a * e * q = v := by omega
      have hPae : Pplus (a * e) ≤ q := by
        apply ti_Pplus_le hqp.one_lt.le
        intro p hp
        rw [Nat.primeFactors_mul (by omega) (by omega)] at hp
        rcases Finset.mem_union.mp hp with h | h
        · have h1 := haz p h
          have : (p:ℝ) < (q:ℝ) := lt_trans h1 hlt
          exact_mod_cast this.le
        · exact ti_le_Pplus (Nat.primeFactors_mono (Dvd.intro q hen) hn0 h)
      rw [if_pos ⟨hqp, by omega, by rw [hsub]; exact hc.1.1, by rw [hsub]; exact hc.1.2, hlt, hPae⟩,
        hsub]
      exact mul_ne_zero (by rw [hedef]; exact hcl) hG
    · show N - a * e * q = v
      omega
  · intro x hx hne
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx
    have hcx : Nat.Prime x.2 ∧ a * x.1 * x.2 < N ∧
        η * (N:ℝ) ≤ ((N - a * x.1 * x.2 : ℕ) : ℝ) ∧ ((N - a * x.1 * x.2 : ℕ) : ℝ) ≤ (1 - η) * (N:ℝ) ∧
        (N:ℝ) ^ lam < (x.2:ℝ) ∧ Pplus (a * x.1) ≤ x.2 := by
      by_contra hc; exact hne (if_neg hc)
    rw [if_pos hcx]
    have hsub : N - (N - a * x.1 * x.2) = a * (x.1 * x.2) := by
      rw [← mul_assoc]; omega
    have hfac : ∀ p ∈ x.1.primeFactors, p ≤ x.2 := by
      intro p hp
      exact le_trans (ti_le_Pplus (Nat.primeFactors_mono (Dvd.intro_left a rfl)
        (Nat.mul_ne_zero (by omega) (by omega)) hp)) hcx.2.2.2.2.2
    have hPP := ti_Pplus_mul_prime hcx.1 (by omega) hfac
    rw [if_pos ⟨⟨hcx.2.2.1, hcx.2.2.2.1⟩, by rw [hsub]; exact Dvd.intro _ rfl⟩, hsub,
      Nat.mul_div_cancel_left _ (by omega)]
    unfold cLam
    rw [hPP, if_pos hcx.2.2.2.2.1, Nat.mul_div_cancel _ hcx.1.pos]

/-- the full regrouping of `Σ_v F(v) G(v)` -/
lemma regroup (ζ lam η : ℝ) (hη : 0 < η) (hlam : 0 < lam) (N : ℕ) (hN : 1 ≤ N)
    (hz : zcut ζ N < (N:ℝ) ^ lam) (Aset : Finset ℕ) (hA : AdmA ζ N Aset) (cs : ℕ → ℝ)
    (G : ℕ → ℝ) :
    ∑ v ∈ Icc 1 N, FvR lam η N Aset cs v * G v =
      ∑ a ∈ Aset, ∑ e ∈ Icc 1 N, ∑ q ∈ Qset lam η N (a * e), cs e * G (N - a * e * q) := by
  have h1 : ∀ v ∈ Icc 1 N, FvR lam η N Aset cs v * G v = ∑ a ∈ Aset,
      (if (η * (N:ℝ) ≤ (v:ℝ) ∧ (v:ℝ) ≤ (1 - η) * (N:ℝ)) ∧ a ∣ N - v then
        cLam lam N cs ((N - v) / a) * G v else 0) := by
    intro v _
    unfold FvR
    split_ifs with hI
    · rw [Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hd : a ∣ N - v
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
  exact regroup_a lam η hη hlam N hN cs G a ha1
    (fun p hp => lt_of_le_of_lt (hpa p hp).2 hz)

/-- **Step A**: `T1 - T2` as a sum over `(a, e)` of `cs e * Ssum (a e)`. -/
theorem T1_sub_T2_eq (ζ lam η : ℝ) (hη : 0 < η) (hlam : 0 < lam) (N : ℕ) (hN : 1 ≤ N)
    (hz : zcut ζ N < (N:ℝ) ^ lam) (Aset : Finset ℕ) (hA : AdmA ζ N Aset) (cs : ℕ → ℝ) :
    T1 ζ lam η N Aset cs - T2 ζ lam η N Aset cs =
      ((∑ a ∈ Aset, ∑ e ∈ Icc 1 N, cs e * Ssum ζ lam η N (a * e) : ℝ) : ℂ) := by
  rw [T1_sub_T2 ζ lam η hη.le, regroup ζ lam η hη hlam N hN hz Aset hA cs]
  congr 1
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro e _
  unfold Ssum
  rw [Finset.mul_sum]

/-! ## Step C: summing the per-`m` asymptotic formula -/

/-- **Step B** (the per-`m` Type I asymptotic, uniform in `m` prime to `N`). -/
def TIPerM : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 →
  ∀ A : ℝ, 0 < A →
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ m : ℕ, 1 ≤ m → Nat.Coprime m N →
    (m:ℝ) * (N:ℝ) ^ lam < (N:ℝ) →
    |Ssum ζ lam η N m - SNe N m * (piLam lam η N m : ℝ)| ≤
      C * ((N:ℝ) / (m:ℝ)) * Real.log (N:ℝ) ^ (-A) +
        C * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) / Real.sqrt (m:ℝ)

lemma sum_inv_sqrt_le (K : ℕ) : ∑ e ∈ Icc 1 K, (1:ℝ) / Real.sqrt (e:ℝ) ≤ 2 * Real.sqrt (K:ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    set s := Real.sqrt (K:ℝ)
    set t := Real.sqrt ((K+1 : ℕ):ℝ)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have hss : s * s = (K:ℝ) := Real.mul_self_sqrt (by positivity)
    have htt : t * t = (K:ℝ) + 1 := by
      rw [Real.mul_self_sqrt (by positivity)]; push_cast; ring
    have h1 : 1 / t ≤ 2 * t - 2 * s := by
      rw [div_le_iff₀ ht]; nlinarith [sq_nonneg (t - s)]
    linarith

lemma sum_inv_sqrt_filter_le (N : ℕ) (Y : ℝ) (hY : 0 ≤ Y) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ e, P e → (e:ℝ) < Y) :
    ∑ e ∈ (Icc 1 N).filter P, (1:ℝ) / Real.sqrt (e:ℝ) ≤ 2 * Real.sqrt Y := by
  have hsub : (Icc 1 N).filter P ⊆ Icc 1 (Nat.floor Y) := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_Icc] at he
    rw [Finset.mem_Icc]
    exact ⟨he.1.1, Nat.le_floor (hP e he.2).le⟩
  calc _ ≤ ∑ e ∈ Icc 1 (Nat.floor Y), (1:ℝ) / Real.sqrt (e:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 * Real.sqrt (Nat.floor Y : ℝ) := sum_inv_sqrt_le _
    _ ≤ 2 * Real.sqrt Y := by
        gcongr; exact Nat.floor_le hY

lemma sum_inv_Icc_le (N : ℕ) : ∑ e ∈ Icc 1 N, (1:ℝ) / (e:ℝ) ≤ 1 + Real.log (N:ℝ) := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

lemma Qset_empty (lam η : ℝ) (N m : ℕ) (hm : 1 ≤ m) (h : ¬ (m:ℝ) * (N:ℝ) ^ lam < (N:ℝ)) :
    Qset lam η N m = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [Qset, Finset.mem_filter] at hq
  obtain ⟨-, -, hmq, -, -, hq1, -⟩ := hq
  apply h
  have hmq' : ((m * q : ℕ) : ℝ) < (N:ℝ) := by exact_mod_cast hmq
  push_cast at hmq'
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  nlinarith

lemma ev_zcut_lt (ζ lam : ℝ) (hζ1 : ζ < 1) (hl : 0 < lam) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → zcut ζ N < (N:ℝ) ^ lam := by
  have ht := (tendsto_rpow_neg_atTop (by linarith : (0:ℝ) < 1 - ζ)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hev := (ht.eventually (gt_mem_nhds hl)).and
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_gt_atTop (0:ℝ)))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N hN
  simp only [Function.comp] at h1 h2
  have hNpos : (0:ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at h2; simp at h2
    · exact_mod_cast h
  set t := Real.log (N:ℝ)
  have hz : t ^ ζ = t ^ (-(1 - ζ)) * t := by
    rw [← Real.rpow_add_one h2.ne']; ring_nf
  unfold zcut
  rw [Real.rpow_def_of_pos hNpos, hz]
  apply Real.exp_lt_exp.mpr
  nlinarith

lemma ev_logpow' (A s : ℝ) (hs : 0 < s) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Real.log (N:ℝ) ^ A ≤ (N:ℝ) ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop A hs).bound one_pos
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (h.and (eventually_ge_atTop (0:ℝ)))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp h'
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N hN
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h2 s)] at h1
  exact le_trans (le_abs_self _) h1

/-- **Blk118TypeI** from the per-`m` formula (Steps A and C). -/
theorem blk118TypeI_of_perM (hP : TIPerM) : Blk118TypeI := by
  intro η hη hη2 ζ hζ hζ1 lam hl hl8 A hA
  obtain ⟨C1, hC1, N1, hB⟩ := hP η hη hη2 ζ hζ hζ1 lam hl hl8 (A + 1) (by linarith)
  obtain ⟨N2, hN2⟩ := ev_logpow' A (lam / 4) (by linarith)
  obtain ⟨N3, hN3⟩ := ev_zcut_lt ζ lam hζ1 hl
  refine ⟨4 * C1, by positivity, max (max N1 N2) (max N3 3), ?_⟩
  intro N hN Aset hAd cs hcs1 hcs2
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3' : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL1 : 1 ≤ Real.log (N:ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have : Real.exp 1 < 3 := Real.exp_one_lt_three
    have : (3:ℝ) ≤ N := by exact_mod_cast hN4
    linarith
  have hL0 : 0 < Real.log (N:ℝ) := by linarith
  set L := Real.log (N:ℝ) with hLdef
  rw [T1_sub_T2_eq ζ lam η hη hl N (by omega) (hN3 N hN3') Aset hAd cs, rhs118,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
  -- the bound for each term
  set X : ℝ := (N:ℝ) ^ (1 - lam)
  set B : ℕ → ℕ → ℝ := fun a e => C1 * ((N:ℝ) / ((a:ℝ) * (e:ℝ))) * L ^ (-(A + 1)) +
    (if ((a * e : ℕ) : ℝ) * (N:ℝ) ^ lam < (N:ℝ) then
      C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) * ((1 / Real.sqrt (a:ℝ)) * (1 / Real.sqrt (e:ℝ))) else 0)
  have hterm : ∀ a ∈ Aset, ∀ e ∈ Icc 1 N,
      |cs e * Ssum ζ lam η N (a * e) - cs e * SNe N (a * e) * (piLam lam η N (a * e) : ℝ)| ≤ B a e := by
    intro a ha e he
    obtain ⟨ha1, -, hacop, -⟩ := hAd.1 a ha
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hB0 : 0 ≤ C1 * ((N:ℝ) / ((a:ℝ) * (e:ℝ))) * L ^ (-(A + 1)) := by positivity
    have hite0 : 0 ≤ (if ((a * e : ℕ) : ℝ) * (N:ℝ) ^ lam < (N:ℝ) then
        C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) * ((1 / Real.sqrt (a:ℝ)) * (1 / Real.sqrt (e:ℝ))) else 0) := by
      split_ifs <;> positivity
    by_cases hce : cs e = 0
    · rw [hce]; simp only [zero_mul, sub_zero, abs_zero, B]; exact add_nonneg hB0 hite0
    have hecop := hcs2 e hce
    have hm1 : 1 ≤ a * e := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    rw [mul_assoc, ← mul_sub, abs_mul]
    have hcs := hcs1 e
    simp only [B]
    by_cases hsm : ((a * e : ℕ) : ℝ) * (N:ℝ) ^ lam < (N:ℝ)
    · have hb := hB N hN1 (a * e) hm1 (Nat.coprime_mul_iff_left.mpr ⟨hacop, hecop⟩) hsm
      rw [if_pos hsm]
      have hsq : Real.sqrt ((a * e : ℕ) : ℝ) = Real.sqrt (a:ℝ) * Real.sqrt (e:ℝ) := by
        push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _
      have heq1 : C1 * ((N:ℝ) / ((a * e : ℕ) : ℝ)) * L ^ (-(A + 1)) =
          C1 * ((N:ℝ) / ((a:ℝ) * (e:ℝ))) * L ^ (-(A + 1)) := by push_cast; ring
      have heq2 : C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) / Real.sqrt ((a * e : ℕ) : ℝ) =
          C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) * ((1 / Real.sqrt (a:ℝ)) * (1 / Real.sqrt (e:ℝ))) := by
        rw [hsq]; field_simp
      rw [heq1, heq2] at hb
      have hX0 := abs_nonneg (Ssum ζ lam η N (a * e) - SNe N (a * e) * (piLam lam η N (a * e) : ℝ))
      calc |cs e| * |Ssum ζ lam η N (a * e) - SNe N (a * e) * (piLam lam η N (a * e) : ℝ)|
          ≤ 1 * |Ssum ζ lam η N (a * e) - SNe N (a * e) * (piLam lam η N (a * e) : ℝ)| :=
            mul_le_mul_of_nonneg_right hcs hX0
        _ ≤ _ := by rw [one_mul]; exact hb
    · have hQ := Qset_empty lam η N (a * e) hm1 hsm
      have h0 : Ssum ζ lam η N (a * e) - SNe N (a * e) * (piLam lam η N (a * e) : ℝ) = 0 := by
        rw [Ssum, ← card_Qset, hQ]; simp
      rw [h0, abs_zero, mul_zero]; exact add_nonneg hB0 hite0
  have hsumB : ∑ a ∈ Aset, ∑ e ∈ Icc 1 N, B a e ≤
      2 * C1 * (N:ℝ) * L ^ (-A) + 2 * C1 * (N:ℝ) ^ (1 - lam / 4) := by
    have hinvA : ∑ a ∈ Aset, (1:ℝ) / (a:ℝ) ≤ 1 := hAd.2
    simp only [B, Finset.sum_add_distrib]
    apply add_le_add
    · have h1 : ∑ a ∈ Aset, ∑ e ∈ Icc 1 N, C1 * ((N:ℝ) / ((a:ℝ) * (e:ℝ))) * L ^ (-(A + 1)) =
          C1 * (N:ℝ) * L ^ (-(A + 1)) * ((∑ a ∈ Aset, (1:ℝ) / (a:ℝ)) *
            ∑ e ∈ Icc 1 N, (1:ℝ) / (e:ℝ)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _
        field_simp
      rw [h1]
      have hH := sum_inv_Icc_le N
      have hS0 : 0 ≤ ∑ a ∈ Aset, (1:ℝ) / (a:ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
      have hE0 : 0 ≤ ∑ e ∈ Icc 1 N, (1:ℝ) / (e:ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
      have hprod : (∑ a ∈ Aset, (1:ℝ) / (a:ℝ)) * ∑ e ∈ Icc 1 N, (1:ℝ) / (e:ℝ) ≤ 2 * L := by
        calc _ ≤ 1 * (1 + L) := mul_le_mul hinvA hH hE0 (by norm_num)
          _ ≤ 2 * L := by linarith
      have hLA : L ^ (-(A + 1)) * L = L ^ (-A) := by
        rw [← Real.rpow_add_one hL0.ne']; ring_nf
      have hc0 : 0 ≤ C1 * (N:ℝ) * L ^ (-(A + 1)) := by positivity
      calc C1 * (N:ℝ) * L ^ (-(A + 1)) * ((∑ a ∈ Aset, (1:ℝ) / (a:ℝ)) *
            ∑ e ∈ Icc 1 N, (1:ℝ) / (e:ℝ)) ≤ C1 * (N:ℝ) * L ^ (-(A + 1)) * (2 * L) :=
              mul_le_mul_of_nonneg_left hprod hc0
        _ = 2 * C1 * (N:ℝ) * (L ^ (-(A + 1)) * L) := by ring
        _ = 2 * C1 * (N:ℝ) * L ^ (-A) := by rw [hLA]
    · have hX0 : 0 ≤ X := by positivity
      have hinner : ∀ a ∈ Aset, ∑ e ∈ Icc 1 N, (if ((a * e : ℕ) : ℝ) * (N:ℝ) ^ lam < (N:ℝ) then
          C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) * ((1 / Real.sqrt (a:ℝ)) * (1 / Real.sqrt (e:ℝ))) else 0)
          ≤ 2 * C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) * Real.sqrt X * ((1:ℝ) / (a:ℝ)) := by
        intro a ha
        obtain ⟨ha1, -⟩ := hAd.1 a ha
        have hapos : (0:ℝ) < a := by exact_mod_cast ha1
        rw [← Finset.sum_filter]
        have hY : ∀ e, ((a * e : ℕ) : ℝ) * (N:ℝ) ^ lam < (N:ℝ) → (e:ℝ) < X / a := by
          intro e he
          have hNl : (0:ℝ) < (N:ℝ) ^ lam := Real.rpow_pos_of_pos hNpos lam
          rw [lt_div_iff₀ hapos]
          have hXe : X * (N:ℝ) ^ lam = N := by
            rw [← Real.rpow_add hNpos]; simp
          push_cast at he
          nlinarith
        have hs := sum_inv_sqrt_filter_le N (X / a) (by positivity) _ hY
        have hsq : Real.sqrt (X / a) = Real.sqrt X / Real.sqrt a := Real.sqrt_div' X hapos.le
        have hsa : Real.sqrt (a:ℝ) * Real.sqrt (a:ℝ) = a := Real.mul_self_sqrt hapos.le
        have hsa0 : 0 < Real.sqrt (a:ℝ) := Real.sqrt_pos.mpr hapos
        have hc0 : 0 ≤ C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) * (1 / Real.sqrt (a:ℝ)) := by positivity
        have hmul : ∀ e : ℕ, C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) * ((1 / Real.sqrt (a:ℝ)) * (1 / Real.sqrt (e:ℝ))) =
            C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) * (1 / Real.sqrt (a:ℝ)) * (1 / Real.sqrt (e:ℝ)) := by
          intro e; ring
        rw [Finset.sum_congr rfl (fun e _ => hmul e), ← Finset.mul_sum]
        calc C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) * (1 / Real.sqrt (a:ℝ)) * ∑ e ∈ (Icc 1 N).filter
              (fun e => ((a * e : ℕ) : ℝ) * (N:ℝ) ^ lam < (N:ℝ)), 1 / Real.sqrt (e:ℝ)
            ≤ C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) * (1 / Real.sqrt (a:ℝ)) * (2 * Real.sqrt (X / a)) :=
              mul_le_mul_of_nonneg_left hs hc0
          _ = 2 * C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) * Real.sqrt X * ((1:ℝ) / (a:ℝ)) := by
              have h1a : (1:ℝ) / (a:ℝ) = 1 / (Real.sqrt (a:ℝ) * Real.sqrt (a:ℝ)) := by rw [hsa]
              rw [hsq, h1a]; field_simp
      calc _ ≤ ∑ a ∈ Aset, 2 * C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) * Real.sqrt X * ((1:ℝ) / (a:ℝ)) :=
            Finset.sum_le_sum hinner
        _ = 2 * C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) * Real.sqrt X * ∑ a ∈ Aset, (1:ℝ) / (a:ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ 2 * C1 * (N:ℝ) ^ ((1:ℝ)/2 + lam/4) * Real.sqrt X * 1 :=
            mul_le_mul_of_nonneg_left hinvA (by positivity)
        _ = 2 * C1 * (N:ℝ) ^ (1 - lam / 4) := by
            rw [mul_one, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le, mul_assoc,
              ← Real.rpow_add hNpos]
            ring_nf
  have hpow : (N:ℝ) ^ (1 - lam / 4) ≤ (N:ℝ) * L ^ (-A) := by
    have h := hN2 N hN2'
    rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one, Real.rpow_neg hNpos.le,
      Real.rpow_neg hL0.le]
    apply mul_le_mul_of_nonneg_left _ hNpos.le
    exact inv_anti₀ (Real.rpow_pos_of_pos hL0 A) h
  calc |∑ a ∈ Aset, (∑ e ∈ Icc 1 N, cs e * Ssum ζ lam η N (a * e) -
          ∑ d ∈ Icc 1 N, cs d * SNe N (a * d) * (piLam lam η N (a * d) : ℝ))|
      ≤ ∑ a ∈ Aset, ∑ e ∈ Icc 1 N, B a e := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a ha => ?_)
        rw [← Finset.sum_sub_distrib]
        exact le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun e he => hterm a ha e he)
    _ ≤ 2 * C1 * (N:ℝ) * L ^ (-A) + 2 * C1 * (N:ℝ) ^ (1 - lam / 4) := hsumB
    _ ≤ 4 * C1 * (N:ℝ) * L ^ (-A) := by nlinarith

/-! ## Statement of the main-term block (Lemma 3.4 and Step 5 of Prop 3.3) -/

/-- `f_e(d) = ν(d) 1_{(d, mN) = 1} / φ(d)` -/
def feT (ζ : ℝ) (N m d : ℕ) : ℝ :=
  if Nat.Coprime d (m * N) then nuz ζ N d / (Nat.totient d : ℝ) else 0

/-- `V = ∏_{p ≤ z, p ∤ mN} (1 - 1/(p-1))` -/
def Vz (ζ : ℝ) (N m : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (Nat.floor (zcut ζ N) + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ m * N),
    (1 - 1 / ((p:ℝ) - 1))

/-- `B_e(v)` with `y = log v` (before using multiplicativity of `φ` in the second sum) -/
def Dm (ζ lam : ℝ) (N m : ℕ) (y : ℝ) : ℝ :=
  (∑ d ∈ Icc 1 (Ucut lam N), feT ζ N m d * (y - Real.log (d:ℝ))) -
  ∑ d ∈ Icc 1 (Ucut lam N), ∑ l ∈ Icc 1 (Ucut lam N),
    (if Nat.Coprime (d * l) (m * N) then
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
        Rr (zcut ζ N) (d * l) / (Nat.totient (d * l) : ℝ) else 0)

/-- **Main-term block**: `V · B_e(v) = S(N; m) + O_A(L^(-A))` uniformly in `m` and `v`. -/
def TIMain : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 → ∀ A : ℝ, 0 < A →
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ m : ℕ, 1 ≤ m → Nat.Coprime m N → m ≤ N →
    ∀ y : ℝ, 0 ≤ y → y ≤ Real.log (N:ℝ) →
      |Vz ζ N m * Dm ζ lam N m y - SNe N m| ≤ C * Real.log (N:ℝ) ^ (-A)

end

end KcSatheTarget

end SourcePart001

