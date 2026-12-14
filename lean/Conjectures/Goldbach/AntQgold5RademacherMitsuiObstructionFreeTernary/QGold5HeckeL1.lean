import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Arithmetic
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Lattice
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Characters

namespace QGold5Mitsui

open scoped BigOperators Classical ComplexConjugate
open Finset Complex Filter Topology Set

noncomputable section

/-! ### Section 1: Valuations `qVal`, factorization, and Möbius / von Mangoldt identities -/

/-- Prime valuation of `z` at a prime `p` in `QGold` (`0` if `z = 0` or `¬ Prime p`). -/
def qVal (z p : QGold) : ℕ :=
  if z ≠ 0 ∧ Prime p then
    ((Finset.range (qnorm z + 1)).filter (fun k => p ^ k ∣ z)).max' ⟨0, by simp⟩
  else 0

lemma qnorm_le_of_dvd {a b : QGold} (hb : b ≠ 0) (h : a ∣ b) : qnorm a ≤ qnorm b :=
  Nat.le_of_dvd ((qnorm_pos_iff b).mpr hb) (qnorm_dvd_of_dvd h)

lemma pow_qVal_dvd {z p : QGold} (hz : z ≠ 0) (hp : Prime p) : p ^ qVal z p ∣ z := by
  have hcond : z ≠ 0 ∧ Prime p := ⟨hz, hp⟩
  have hq : qVal z p = ((Finset.range (qnorm z + 1)).filter (fun k => p ^ k ∣ z)).max' ⟨0, by simp⟩ := by
    simp [qVal, hcond]
  rw [hq]
  have hmem := Finset.max'_mem ((Finset.range (qnorm z + 1)).filter (fun k => p ^ k ∣ z)) ⟨0, by simp⟩
  exact (Finset.mem_filter.mp hmem).2

lemma pow_dvd_iff_le_qVal {z p : QGold} (hz : z ≠ 0) (hp : Prime p) (k : ℕ) :
    p ^ k ∣ z ↔ k ≤ qVal z p := by
  constructor
  · intro hd
    have hgn : qnorm p ^ k ≤ qnorm z := by rw [← qnorm_pow]; exact qnorm_le_of_dvd hz hd
    have hk_lt : k < qnorm z + 1 := by
      have h4 : 4 ≤ qnorm p := four_le_qnorm_of_prime hp
      have hpow : k < 2 ^ k := Nat.lt_two_pow_self
      have h2p : 2 ^ k ≤ qnorm p ^ k := Nat.pow_le_pow_left (by omega) k
      omega
    have hcond : z ≠ 0 ∧ Prime p := ⟨hz, hp⟩
    have hq : qVal z p = ((Finset.range (qnorm z + 1)).filter (fun k => p ^ k ∣ z)).max' ⟨0, by simp⟩ := by
      simp [qVal, hcond]
    rw [hq]
    exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hd⟩)
  · intro hle
    exact dvd_trans (pow_dvd_pow p hle) (pow_qVal_dvd hz hp)

lemma qVal_pos_iff {z p : QGold} (hz : z ≠ 0) (hp : Prime p) : 0 < qVal z p ↔ p ∣ z := by
  have h := pow_dvd_iff_le_qVal hz hp 1
  simp only [pow_one] at h; rw [h]; omega

lemma qVal_mul {x y p : QGold} (hx : x ≠ 0) (hy : y ≠ 0) (hp : Prime p) :
    qVal (x * y) p = qVal x p + qVal y p := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    set kx := qVal x p with hkx_def
    set ky := qVal y p with hky_def
    have hd : p ^ (kx + ky + 1) ∣ x * y :=
      (pow_dvd_iff_le_qVal (mul_ne_zero hx hy) hp _).mpr hgt
    obtain ⟨rx, hrx⟩ := pow_qVal_dvd hx hp
    obtain ⟨ry, hry⟩ := pow_qVal_dvd hy hp
    have hnd_x : ¬ p ∣ rx := by
      intro hprx
      rcases hprx with ⟨c, rfl⟩
      have : p ^ (kx + 1) ∣ x := ⟨c, by rw [pow_succ, hrx]; ring⟩
      have := (pow_dvd_iff_le_qVal hx hp _).mp this
      omega
    have hnd_y : ¬ p ∣ ry := by
      intro hpry
      rcases hpry with ⟨c, rfl⟩
      have : p ^ (ky + 1) ∣ y := ⟨c, by rw [pow_succ, hry]; ring⟩
      have := (pow_dvd_iff_le_qVal hy hp _).mp this
      omega
    have hdiv : p ^ (kx + ky) * p ∣ p ^ (kx + ky) * (rx * ry) := by
      rw [← pow_succ]
      have hxy_eq : x * y = p ^ (kx + ky) * (rx * ry) := by
        rw [hrx, hry, pow_add]; ring
      rwa [← hxy_eq]
    have hpr : p ∣ rx * ry := (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hdiv
    rcases hp.dvd_or_dvd hpr with h1 | h2
    · exact hnd_x h1
    · exact hnd_y h2
  · rw [← pow_dvd_iff_le_qVal (mul_ne_zero hx hy) hp, pow_add]
    exact mul_dvd_mul (pow_qVal_dvd hx hp) (pow_qVal_dvd hy hp)

lemma qVal_pow {z p : QGold} (hz : z ≠ 0) (hp : Prime p) (k : ℕ) :
    qVal (z ^ k) p = k * qVal z p := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    by_contra hne
    have : p ∣ 1 := (qVal_pos_iff one_ne_zero hp).mp (Nat.pos_of_ne_zero hne)
    exact hp.not_isUnit (isUnit_of_dvd_one this)
  | succ k ih =>
    rw [pow_succ, qVal_mul (pow_ne_zero k hz) hz hp, ih, Nat.succ_mul]

lemma qVal_of_associated {x y p : QGold} (hx : x ≠ 0) (hp : Prime p) (h : Associated x y) :
    qVal x p = qVal y p := by
  have hy : y ≠ 0 := fun h0 => hx (by rcases h.symm with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact hu.symm)
  apply le_antisymm
  · rw [← pow_dvd_iff_le_qVal hy hp, ← h.dvd_iff_dvd_right]; exact pow_qVal_dvd hx hp
  · rw [← pow_dvd_iff_le_qVal hx hp, h.dvd_iff_dvd_right]; exact pow_qVal_dvd hy hp

lemma qVal_toPrimary {z p : QGold} (hz : z ≠ 0) (hp : Prime p) :
    qVal (toPrimary z) p = qVal z p :=
  qVal_of_associated (toPrimary_isPrimary hz).ne_zero hp (toPrimary_associated z)

lemma qVal_self_of_prime {p : QGold} (hp : Prime p) : qVal p p = 1 := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have hd : p ^ 2 ∣ p := (pow_dvd_iff_le_qVal hp.ne_zero hp 2).mpr hgt
    have hgn : qnorm p ^ 2 ≤ qnorm p := by rw [← qnorm_pow]; exact qnorm_le_of_dvd hp.ne_zero hd
    have h4 := four_le_qnorm_of_prime hp
    nlinarith
  · exact (pow_dvd_iff_le_qVal hp.ne_zero hp 1).mp (by simp)

lemma qVal_eq_zero_of_not_mem {z p : QGold} (hz : z ≠ 0) (hpp : IsPrimary p) (hp : Prime p)
    (hnot : p ∉ qPrimeDivisors z) : qVal z p = 0 := by
  by_contra hne
  have hd : p ∣ z := (qVal_pos_iff hz hp).mp (Nat.pos_of_ne_zero hne)
  exact hnot ((mem_qPrimeDivisors hz).mpr ⟨hpp, hp, hd⟩)

lemma qVal_prime_of_ne {p q : QGold} (hp1 : IsPrimary p) (hp2 : Prime p)
    (hq1 : IsPrimary q) (hq2 : Prime q) (hne : p ≠ q) : qVal p q = 0 := by
  by_contra h0
  have hd : q ∣ p := (qVal_pos_iff hp2.ne_zero hq2).mp (Nat.pos_of_ne_zero h0)
  have hass := associated_of_prime_dvd_prime hq2 hp2 hd
  apply hne
  rw [← toPrimary_eq_of_isPrimary hp1, ← toPrimary_eq_of_isPrimary hq1, toPrimary_eq_iff_associated]
  exact hass.symm

lemma qVal_prod {ι : Type*} {s : Finset ι} {f : ι → QGold} {p : QGold}
    (hf : ∀ i ∈ s, f i ≠ 0) (hp : Prime p) :
    qVal (∏ i ∈ s, f i) p = ∑ i ∈ s, qVal (f i) p := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    by_contra hne
    have : p ∣ 1 := (qVal_pos_iff one_ne_zero hp).mp (Nat.pos_of_ne_zero hne)
    exact hp.not_isUnit (isUnit_of_dvd_one this)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      qVal_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)) hp,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma qnorm_prod {ι : Type*} (s : Finset ι) (f : ι → QGold) :
    qnorm (∏ i ∈ s, f i) = ∏ i ∈ s, qnorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, qnorm_mul, ih]

/-- Every nonzero element `z` is associated to `∏ p ∈ qPrimeDivisors z, p ^ qVal z p`. -/
lemma associated_prod_qPrimeDivisors (z : QGold) (hz : z ≠ 0) :
    Associated (∏ p ∈ qPrimeDivisors z, p ^ qVal z p) z := by
  suffices h : ∀ N : ℕ, ∀ w : QGold, w ≠ 0 → qnorm w ≤ N →
      Associated (∏ p ∈ qPrimeDivisors w, p ^ qVal w p) w from h (qnorm z) z hz le_rfl
  intro N
  induction N with
  | zero =>
    intro w hw hle
    have := (qnorm_pos_iff w).mpr hw; omega
  | succ N ih =>
    intro w hw hle
    by_cases hu : IsUnit w
    · have hemp : qPrimeDivisors w = ∅ := by
        ext p; simp only [mem_qPrimeDivisors hw, Finset.notMem_empty, iff_false]
        rintro ⟨_, hp, hpw⟩
        exact hp.not_isUnit (isUnit_of_dvd_unit hpw hu)
      rw [hemp, Finset.prod_empty]
      exact ⟨hu.unit, by rw [one_mul]; exact hu.unit_spec⟩
    · obtain ⟨p0, hp0_irr, hp0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hw
      have hp0 : Prime p0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp0_irr
      set p : QGold := toPrimary p0
      have hp_prim : IsPrimary p := toPrimary_isPrimary hp0.ne_zero
      have hp : Prime p := (toPrimary_associated p0).prime_iff.mpr hp0
      have hpw : p ∣ w := (toPrimary_associated p0).dvd_iff_dvd_left.mpr hp0_dvd
      set kw := qVal w p with hkw_def
      have hk_pos : 0 < kw := (qVal_pos_iff hw hp).mpr hpw
      obtain ⟨r, hr⟩ := pow_qVal_dvd hw hp
      have hr0 : r ≠ 0 := fun h0 => hw (by rw [hr, h0, mul_zero])
      have hnd : ¬ p ∣ r := by
        intro hpr; rcases hpr with ⟨c, rfl⟩
        have : p ^ (kw + 1) ∣ w := ⟨c, by rw [pow_succ, hr]; ring⟩
        have := (pow_dvd_iff_le_qVal hw hp _).mp this
        omega
      have hr_lt : qnorm r ≤ N := by
        have hgn : qnorm w = qnorm p ^ kw * qnorm r := by rw [hr, qnorm_mul, qnorm_pow]
        have h4 : 4 ≤ qnorm p := four_le_qnorm_of_prime hp
        have h4k : 4 ≤ qnorm p ^ kw :=
          le_trans h4 (Nat.le_self_pow hk_pos.ne' _)
        have hrpos : 1 ≤ qnorm r := (qnorm_pos_iff r).mpr hr0
        nlinarith
      have hih := ih r hr0 hr_lt
      have hp_not_r : p ∉ qPrimeDivisors r := fun hmem => hnd ((mem_qPrimeDivisors hr0).mp hmem).2.2
      have hpf_eq : qPrimeDivisors w = insert p (qPrimeDivisors r) := by
        ext q
        simp only [mem_qPrimeDivisors hw, mem_qPrimeDivisors hr0, Finset.mem_insert]
        constructor
        · rintro ⟨hq1, hq2, hqw⟩
          rw [hr] at hqw
          rcases hq2.dvd_or_dvd hqw with h1 | h2
          · left
            have hass := associated_of_prime_dvd_prime hq2 hp (hq2.dvd_of_dvd_pow h1)
            rw [← toPrimary_eq_of_isPrimary hq1, ← toPrimary_eq_of_isPrimary hp_prim,
              toPrimary_eq_iff_associated]
            exact hass
          · right; exact ⟨hq1, hq2, h2⟩
        · rintro (rfl | ⟨hq1, hq2, hqr⟩)
          · exact ⟨hp_prim, hp, hpw⟩
          · exact ⟨hq1, hq2, dvd_trans hqr (by rw [hr]; exact dvd_mul_left r _)⟩
      rw [hpf_eq, Finset.prod_insert hp_not_r]
      have hcongr : ∏ q ∈ qPrimeDivisors r, q ^ qVal w q = ∏ q ∈ qPrimeDivisors r, q ^ qVal r q := by
        refine Finset.prod_congr rfl fun q hq => ?_
        have hq1 := ((mem_qPrimeDivisors hr0).mp hq).1
        have hq2 := ((mem_qPrimeDivisors hr0).mp hq).2.1
        have hne : p ≠ q := fun h => hp_not_r (h ▸ hq)
        rw [hr, qVal_mul (pow_ne_zero _ hp.ne_zero) hr0 hq2, qVal_pow hp.ne_zero hq2,
          qVal_prime_of_ne hp_prim hp hq1 hq2 hne, mul_zero, zero_add]
      rw [hcongr]
      have hmul_ass := (Associated.refl (p ^ kw)).mul_mul hih
      rwa [← hr] at hmul_ass

lemma qnorm_eq_prod_qPrimeDivisors {z : QGold} (hz : z ≠ 0) :
    qnorm z = ∏ p ∈ qPrimeDivisors z, qnorm p ^ qVal z p := by
  have hass := associated_prod_qPrimeDivisors z hz
  rw [← qnorm_eq_of_associated hass, qnorm_prod]
  refine Finset.prod_congr rfl fun p _ => qnorm_pow p _

lemma squarefree_iff_qVal_le_one {z : QGold} (hz : z ≠ 0) :
    Squarefree z ↔ ∀ p ∈ qPrimeDivisors z, qVal z p ≤ 1 := by
  constructor
  · intro hsq p hp
    have hprime := ((mem_qPrimeDivisors hz).mp hp).2.1
    by_contra hgt; push Not at hgt
    have hd : p * p ∣ z := by rw [← sq]; exact (pow_dvd_iff_le_qVal hz hprime 2).mpr hgt
    exact hprime.not_isUnit (hsq p hd)
  · intro hle x hx
    by_contra hnu
    have hx0 : x ≠ 0 := fun h0 => hz (zero_dvd_iff.mp (by rw [h0, zero_mul] at hx; exact hx))
    obtain ⟨p0, hp0_irr, hp0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx0
    have hp0 : Prime p0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp0_irr
    set p := toPrimary p0
    have hp1 : IsPrimary p := toPrimary_isPrimary hp0.ne_zero
    have hp2 : Prime p := (toPrimary_associated p0).prime_iff.mpr hp0
    have hpx : p ∣ x := (toPrimary_associated p0).dvd_iff_dvd_left.mpr hp0_dvd
    have hp2z : p ^ 2 ∣ z := dvd_trans (by rw [sq]; exact mul_dvd_mul hpx hpx) hx
    have hmem : p ∈ qPrimeDivisors z :=
      (mem_qPrimeDivisors hz).mpr ⟨hp1, hp2, dvd_trans (dvd_pow_self p (by norm_num)) hp2z⟩
    have h2 : 2 ≤ qVal z p := (pow_dvd_iff_le_qVal hz hp2 2).mp hp2z
    have h1 := hle p hmem
    omega

/-- Möbius inversion identity: `∑ e ∈ qDivisors z, qMu e = if IsUnit z then 1 else 0`. -/
lemma sum_qDivisors_qMu {z : QGold} (hz : z ≠ 0) :
    ∑ e ∈ qDivisors z, qMu e = if IsUnit z then 1 else 0 := by
  -- Restrict to squarefree divisors, which biject with powerset of qPrimeDivisors z
  have hfilt : ∑ e ∈ qDivisors z, qMu e =
      ∑ e ∈ (qDivisors z).filter Squarefree, qMu e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases hsq : Squarefree e
    · simp [hsq]
    · have he0 : e ≠ 0 := ((mem_qDivisors hz).mp he).1.ne_zero
      simp [qMu, he0, hsq]
  rw [hfilt]
  have hbij : ∑ e ∈ (qDivisors z).filter Squarefree, qMu e =
      ∑ S ∈ (qPrimeDivisors z).powerset, (-1 : ℤ) ^ S.card := by
    symm
    refine Finset.sum_bij (fun S _ => toPrimary (∏ p ∈ S, p)) ?_ ?_ ?_ ?_
    · intro S hS
      have hsub := Finset.mem_powerset.mp hS
      have hne : (∏ p ∈ S, p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1.ne_zero
      have hprim := toPrimary_isPrimary hne
      have hdvd : toPrimary (∏ p ∈ S, p) ∣ z := by
        rw [(toPrimary_associated _).dvd_iff_dvd_left]
        have h1 : (∏ p ∈ S, p) ∣ ∏ p ∈ qPrimeDivisors z, p ^ qVal z p := by
          calc (∏ p ∈ S, p) ∣ ∏ p ∈ S, p ^ qVal z p := Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
                dvd_pow_self p ((qVal_pos_iff hz ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1).mpr
                  ((mem_qPrimeDivisors hz).mp (hsub hp)).2.2).ne'
            _ ∣ ∏ p ∈ qPrimeDivisors z, p ^ qVal z p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
        exact dvd_trans h1 (associated_prod_qPrimeDivisors z hz).dvd
      have hsq : Squarefree (toPrimary (∏ p ∈ S, p)) := by
        rw [squarefree_iff_qVal_le_one hprim.ne_zero]
        intro q hq
        have hq1 := ((mem_qPrimeDivisors hprim.ne_zero).mp hq).1
        have hq2 := ((mem_qPrimeDivisors hprim.ne_zero).mp hq).2.1
        rw [qVal_toPrimary hne hq2, qVal_prod (fun p hp => ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1.ne_zero) hq2]
        have hterm : ∀ p ∈ S, qVal p q = if p = q then 1 else 0 := by
          intro p hp
          by_cases hpq : p = q
          · subst hpq; simp [qVal_self_of_prime hq2]
          · simp [hpq, qVal_prime_of_ne ((mem_qPrimeDivisors hz).mp (hsub hp)).1
              ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1 hq1 hq2 hpq]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs <;> omega
      exact Finset.mem_filter.mpr ⟨(mem_qDivisors hz).mpr ⟨hprim, hdvd⟩, hsq⟩
    · intro S1 hS1 S2 hS2 heq
      have hsub1 := Finset.mem_powerset.mp hS1
      have hsub2 := Finset.mem_powerset.mp hS2
      have hne1 : (∏ p ∈ S1, p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => ((mem_qPrimeDivisors hz).mp (hsub1 hp)).2.1.ne_zero
      have hne2 : (∏ p ∈ S2, p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => ((mem_qPrimeDivisors hz).mp (hsub2 hp)).2.1.ne_zero
      ext q
      by_cases hqz : q ∈ qPrimeDivisors z
      · have hq1 := ((mem_qPrimeDivisors hz).mp hqz).1
        have hq2 := ((mem_qPrimeDivisors hz).mp hqz).2.1
        have hveq : qVal (∏ p ∈ S1, p) q = qVal (∏ p ∈ S2, p) q := by
          rw [← qVal_toPrimary hne1 hq2, heq, qVal_toPrimary hne2 hq2]
        rw [qVal_prod (fun p hp => ((mem_qPrimeDivisors hz).mp (hsub1 hp)).2.1.ne_zero) hq2,
          qVal_prod (fun p hp => ((mem_qPrimeDivisors hz).mp (hsub2 hp)).2.1.ne_zero) hq2] at hveq
        have ht1 : ∀ p ∈ S1, qVal p q = if p = q then 1 else 0 := fun p hp => by
          by_cases hpq : p = q
          · subst hpq; simp [qVal_self_of_prime hq2]
          · simp [hpq, qVal_prime_of_ne ((mem_qPrimeDivisors hz).mp (hsub1 hp)).1
              ((mem_qPrimeDivisors hz).mp (hsub1 hp)).2.1 hq1 hq2 hpq]
        have ht2 : ∀ p ∈ S2, qVal p q = if p = q then 1 else 0 := fun p hp => by
          by_cases hpq : p = q
          · subst hpq; simp [qVal_self_of_prime hq2]
          · simp [hpq, qVal_prime_of_ne ((mem_qPrimeDivisors hz).mp (hsub2 hp)).1
              ((mem_qPrimeDivisors hz).mp (hsub2 hp)).2.1 hq1 hq2 hpq]
        rw [Finset.sum_congr rfl ht1, Finset.sum_congr rfl ht2, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hveq
        by_cases h1 : q ∈ S1 <;> by_cases h2 : q ∈ S2 <;> simp [h1, h2] at hveq ⊢
      · exact ⟨fun h => absurd (hsub1 h) hqz, fun h => absurd (hsub2 h) hqz⟩
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨hed, hsq⟩
      rcases (mem_qDivisors hz).mp hed with ⟨hep, hed_dvd⟩
      have hsub : qPrimeDivisors e ⊆ qPrimeDivisors z := fun p hp =>
        (mem_qPrimeDivisors hz).mpr ⟨((mem_qPrimeDivisors hep.ne_zero).mp hp).1,
          ((mem_qPrimeDivisors hep.ne_zero).mp hp).2.1,
          dvd_trans ((mem_qPrimeDivisors hep.ne_zero).mp hp).2.2 hed_dvd⟩
      refine ⟨qPrimeDivisors e, Finset.mem_powerset.mpr hsub, ?_⟩
      have hprod_eq : ∏ p ∈ qPrimeDivisors e, p = ∏ p ∈ qPrimeDivisors e, p ^ qVal e p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have h1 : 1 ≤ qVal e p := (qVal_pos_iff hep.ne_zero
          ((mem_qPrimeDivisors hep.ne_zero).mp hp).2.1).mpr ((mem_qPrimeDivisors hep.ne_zero).mp hp).2.2
        have hle := (squarefree_iff_qVal_le_one hep.ne_zero).mp hsq p hp
        have heq1 : qVal e p = 1 := by omega
        rw [heq1, pow_one]
      rw [hprod_eq]
      exact (toPrimary_eq_iff_associated.mpr (associated_prod_qPrimeDivisors e hep.ne_zero)).trans
        (toPrimary_eq_of_isPrimary hep)
    · intro S hS
      have hsub := Finset.mem_powerset.mp hS
      have hne : (∏ p ∈ S, p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1.ne_zero
      have hprim := toPrimary_isPrimary hne
      have hsq : Squarefree (toPrimary (∏ p ∈ S, p)) := by
        rw [squarefree_iff_qVal_le_one hprim.ne_zero]
        intro q hq
        have hq1 := ((mem_qPrimeDivisors hprim.ne_zero).mp hq).1
        have hq2 := ((mem_qPrimeDivisors hprim.ne_zero).mp hq).2.1
        rw [qVal_toPrimary hne hq2, qVal_prod (fun p hp => ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1.ne_zero) hq2]
        have hterm : ∀ p ∈ S, qVal p q = if p = q then 1 else 0 := fun p hp => by
          by_cases hpq : p = q
          · subst hpq; simp [qVal_self_of_prime hq2]
          · simp [hpq, qVal_prime_of_ne ((mem_qPrimeDivisors hz).mp (hsub hp)).1
              ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1 hq1 hq2 hpq]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs <;> omega
      have hpf : qPrimeDivisors (toPrimary (∏ p ∈ S, p)) = S := by
        ext q
        rw [qPrimeDivisors_of_associated (toPrimary_associated _), mem_qPrimeDivisors hne]
        constructor
        · rintro ⟨hq1, hq2, hqd⟩
          have hpos : 0 < qVal (∏ p ∈ S, p) q := (qVal_pos_iff hne hq2).mpr hqd
          rw [qVal_prod (fun p hp => ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1.ne_zero) hq2] at hpos
          have hterm : ∀ p ∈ S, qVal p q = if p = q then 1 else 0 := fun p hp => by
            by_cases hpq : p = q
            · subst hpq; simp [qVal_self_of_prime hq2]
            · simp [hpq, qVal_prime_of_ne ((mem_qPrimeDivisors hz).mp (hsub hp)).1
                ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1 hq1 hq2 hpq]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hpos
          by_contra hnot; simp [hnot] at hpos
        · intro hq
          exact ⟨((mem_qPrimeDivisors hz).mp (hsub hq)).1,
            ((mem_qPrimeDivisors hz).mp (hsub hq)).2.1, Finset.dvd_prod_of_mem _ hq⟩
      unfold qMu
      rw [ite_eq_right hprim.ne_zero, ite_eq_left hsq, hpf]
  rw [hbij]
  by_cases hu : IsUnit z
  · rw [ite_eq_left hu]
    have hemp : qPrimeDivisors z = ∅ := by
      ext p; simp only [mem_qPrimeDivisors hz, Finset.notMem_empty, iff_false]
      rintro ⟨_, hp, hpw⟩; exact hp.not_isUnit (isUnit_of_dvd_unit hpw hu)
    simp [hemp]
  · rw [ite_eq_right hu]
    obtain ⟨p0, hp0_irr, hp0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hz
    have hp0 : Prime p0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp0_irr
    set p := toPrimary p0
    have hp_mem : p ∈ qPrimeDivisors z :=
      (mem_qPrimeDivisors hz).mpr ⟨toPrimary_isPrimary hp0.ne_zero,
        (toPrimary_associated p0).prime_iff.mpr hp0, (toPrimary_associated p0).dvd_iff_dvd_left.mpr hp0_dvd⟩
    have hpow : ∑ S ∈ (qPrimeDivisors z).powerset, (-1 : ℤ) ^ S.card =
        ∏ _q ∈ qPrimeDivisors z, ((-1 : ℤ) + (1 : ℤ)) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp [Finset.prod_const]
    rw [hpow]
    exact Finset.prod_eq_zero hp_mem (by norm_num)

/-- Von Mangoldt divisor identity: `∑ e ∈ qDivisors z, qLambda e = log(qnorm z)`. -/
lemma sum_qDivisors_qLambda {z : QGold} (hz : z ≠ 0) :
    ∑ e ∈ qDivisors z, qLambda e = Real.log (qnorm z : ℝ) := by
  rw [qnorm_eq_prod_qPrimeDivisors hz, Nat.cast_prod, Real.log_prod (fun p hp => by
    have hpos : 0 < qnorm p := (qnorm_pos_iff p).mpr ((mem_qPrimeDivisors hz).mp hp).2.1.ne_zero
    exact_mod_cast pow_ne_zero (qVal z p) hpos.ne')]
  -- Partition divisors where qLambda ≠ 0 into pairs (p, k) with p ∈ qPrimeDivisors z and 1 ≤ k ≤ qVal z p
  let T : Finset (Σ p : QGold, ℕ) := (qPrimeDivisors z).sigma (fun p => Finset.Icc 1 (qVal z p))
  have hsum_rhs : ∑ p ∈ qPrimeDivisors z, Real.log ((qnorm p ^ qVal z p : ℕ) : ℝ) =
      ∑ t ∈ T, Real.log (qnorm t.1 : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only
    rw [Nat.cast_pow, Real.log_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hsum_rhs]
  have hfilt : ∑ e ∈ qDivisors z, qLambda e =
      ∑ e ∈ (qDivisors z).filter (fun e => qLambda e ≠ 0), qLambda e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => by by_cases h : qLambda e = 0 <;> simp [h]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun t _ => toPrimary (t.1 ^ t.2)) ?_ ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_sigma.mp ht with ⟨hp, hk⟩
    rcases (mem_qPrimeDivisors hz).mp hp with ⟨hp1, hp2, _⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    have hne : t.1 ^ t.2 ≠ 0 := pow_ne_zero _ hp2.ne_zero
    have hdvd : toPrimary (t.1 ^ t.2) ∣ z :=
      (toPrimary_associated _).dvd_iff_dvd_left.mpr ((pow_dvd_iff_le_qVal hz hp2 t.2).mpr hk2)
    refine Finset.mem_filter.mpr ⟨(mem_qDivisors hz).mpr ⟨toPrimary_isPrimary hne, hdvd⟩, ?_⟩
    rw [qLambda_of_associated (toPrimary_associated _), qLambda_prime_pow hp2 hk1]
    exact (Real.log_pos (by exact_mod_cast (show 1 < qnorm t.1 by have := four_le_qnorm_of_prime hp2; omega))).ne'
  · intro t1 ht1 t2 ht2 heq
    rcases Finset.mem_sigma.mp ht1 with ⟨hp1, hk1⟩
    rcases Finset.mem_sigma.mp ht2 with ⟨hp2, hk2⟩
    have h1 := (mem_qPrimeDivisors hz).mp hp1
    have h2 := (mem_qPrimeDivisors hz).mp hp2
    have h1k := (Finset.mem_Icc.mp hk1).1
    have h2k := (Finset.mem_Icc.mp hk2).1
    have hass : Associated (t1.1 ^ t1.2) (t2.1 ^ t2.2) := toPrimary_eq_iff_associated.mp heq
    have hdvd : t1.1 ∣ t2.1 ^ t2.2 := dvd_trans (dvd_pow_self t1.1 (by omega)) hass.dvd
    have hass_p : Associated t1.1 t2.1 := associated_of_prime_dvd_prime h1.2.1 h2.2.1 (h1.2.1.dvd_of_dvd_pow hdvd)
    have hpeq : t1.1 = t2.1 := by
      rw [← toPrimary_eq_of_isPrimary h1.1, ← toPrimary_eq_of_isPrimary h2.1, toPrimary_eq_iff_associated]
      exact hass_p
    have hgn : qnorm t1.1 ^ t1.2 = qnorm t2.1 ^ t2.2 := by
      rw [← qnorm_pow, ← qnorm_pow, qnorm_eq_of_associated hass]
    rw [hpeq] at hgn
    have hkeq : t1.2 = t2.2 := Nat.pow_right_injective
      (by have := four_le_qnorm_of_prime h2.2.1; omega) hgn
    exact Sigma.ext hpeq (heq_of_eq hkeq)
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨hed, hlam⟩
    rcases (mem_qDivisors hz).mp hed with ⟨hep, hez⟩
    have hex : ∃ (p : QGold) (k : ℕ), IsPrimary p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) e := by
      by_contra hno; unfold qLambda at hlam; rw [dite_eq_right hno] at hlam; exact hlam rfl
    rcases hex with ⟨p, k, hp1, hp2, hk1, hass⟩
    have hpkz : p ^ k ∣ z := dvd_trans hass.dvd hez
    have hpz : p ∣ z := dvd_trans (dvd_pow_self p (by omega)) hpkz
    have hk_le : k ≤ qVal z p := (pow_dvd_iff_le_qVal hz hp2 k).mp hpkz
    refine ⟨⟨p, k⟩, Finset.mem_sigma.mpr ⟨(mem_qPrimeDivisors hz).mpr ⟨hp1, hp2, hpz⟩,
      Finset.mem_Icc.mpr ⟨hk1, hk_le⟩⟩, ?_⟩
    rw [← toPrimary_eq_of_isPrimary hep, toPrimary_eq_iff_associated]
    exact hass
  · intro t ht
    rcases Finset.mem_sigma.mp ht with ⟨hp, hk⟩
    have hp2 := ((mem_qPrimeDivisors hz).mp hp).2.1
    have hk1 := (Finset.mem_Icc.mp hk).1
    rw [qLambda_of_associated (toPrimary_associated _), qLambda_prime_pow hp2 hk1]

/-! ### Section 2: Quadratic character `chi5` and prime splitting in `QGold = ℤ[(1+√5)/2]` -/

private def chi5Int (x : ZMod 5) : ℤ :=
  match x.val with
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 4 => 1
  | _ => 0

/-- The primitive quadratic Dirichlet character modulo 5 (`χ₅`) associated to `ℚ(√5)`. -/
def chi5 : DirichletCharacter ℂ 5 where
  toFun x := (chi5Int x : ℂ)
  map_one' := by exact_mod_cast (by decide : chi5Int 1 = 1)
  map_mul' a b := by
    have hint : ∀ x y : ZMod 5, chi5Int (x * y) = chi5Int x * chi5Int y := by decide
    have h := congrArg (Int.cast (R := ℂ)) (hint a b)
    simpa only [Int.cast_mul] using h
  map_nonunit' a ha := by
    fin_cases a
    · exact_mod_cast (by decide : chi5Int 0 = 0)
    · exfalso; exact ha isUnit_one
    · exfalso; exact ha ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
    · exfalso; exact ha ⟨⟨3, 2, by decide, by decide⟩, rfl⟩
    · exfalso; exact ha ⟨⟨4, 4, by decide, by decide⟩, rfl⟩

lemma chi5_ne_one : chi5 ≠ 1 := by
  intro h
  have h2 := congrArg (fun f : DirichletCharacter ℂ 5 => f (2 : ZMod 5)) h
  have hL : chi5 (2 : ZMod 5) = -1 := by
    change (chi5Int (2 : ZMod 5) : ℂ) = -1; exact_mod_cast (by decide : chi5Int 2 = -1)
  have hR : (1 : DirichletCharacter ℂ 5) (2 : ZMod 5) = 1 :=
    MulChar.one_apply ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  rw [hL, hR] at h2; norm_num at h2

lemma chi5_sq : chi5 ^ 2 = 1 := by
  ext u
  have hsq : ∀ x : (ZMod 5)ˣ, chi5Int (x : ZMod 5) * chi5Int (x : ZMod 5) = 1 := by decide
  rw [pow_two, MulChar.mul_apply, MulChar.one_apply u.isUnit]
  change (chi5Int (u : ZMod 5) : ℂ) * (chi5Int (u : ZMod 5) : ℂ) = 1
  exact_mod_cast hsq u

lemma chi5_isPrimitive : chi5.IsPrimitive := by
  unfold DirichletCharacter.IsPrimitive
  have hdvd : chi5.conductor ∣ 5 := DirichletCharacter.conductor_dvd_level chi5
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h1 | h5
  · exfalso
    have hfac := DirichletCharacter.factorsThrough_conductor chi5
    rw [h1] at hfac
    rcases hfac with ⟨h15, χ₀, hχ₀⟩
    have hχ₀1 : χ₀ = 1 := by
      ext u
      have hu : u = 1 := Subsingleton.elim _ _
      rw [hu, Units.val_one, map_one, map_one]
    rw [hχ₀1, map_one] at hχ₀
    exact chi5_ne_one hχ₀
  · exact h5

lemma chi5_apply_nat (n : ℕ) :
    chi5 (n : ZMod 5) =
      if Nat.mod n 5 = 1 ∨ Nat.mod n 5 = 4 then 1
      else if Nat.mod n 5 = 2 ∨ Nat.mod n 5 = 3 then -1 else 0 := by
  have hcast : (n : ZMod 5) = ((Nat.mod n 5 : ℕ) : ZMod 5) := by
    have h : 5 * (n / 5) + Nat.mod n 5 = n := Nat.div_add_mod n 5
    calc (n : ZMod 5) = ((5 * (n / 5) + Nat.mod n 5 : ℕ) : ZMod 5) := by rw [h]
      _ = ((5 : ℕ) : ZMod 5) * ((n / 5 : ℕ) : ZMod 5) + ((Nat.mod n 5 : ℕ) : ZMod 5) := by push_cast; ring
      _ = ((Nat.mod n 5 : ℕ) : ZMod 5) := by
            have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
            rw [h5, zero_mul, zero_add]
  rw [hcast]
  have hlt : Nat.mod n 5 < 5 := Nat.mod_lt n (by norm_num)
  interval_cases h : Nat.mod n 5
  · change (chi5Int (0 : ZMod 5) : ℂ) = 0; exact_mod_cast (by decide : chi5Int 0 = 0)
  · change (chi5Int (1 : ZMod 5) : ℂ) = 1; exact_mod_cast (by decide : chi5Int 1 = 1)
  · change (chi5Int (2 : ZMod 5) : ℂ) = -1; exact_mod_cast (by decide : chi5Int 2 = -1)
  · change (chi5Int (3 : ZMod 5) : ℂ) = -1; exact_mod_cast (by decide : chi5Int 3 = -1)
  · change (chi5Int (4 : ZMod 5) : ℂ) = 1; exact_mod_cast (by decide : chi5Int 4 = 1)

lemma qnorm_natCast (n : ℕ) : qnorm (n : QGold) = n ^ 2 := by
  unfold qnorm
  have h : ((n : QGold)).norm = (n : ℤ) ^ 2 := by
    simp [QuadraticAlgebra.norm_def, sq]
  rw [h, ← Nat.cast_pow, Int.natAbs_natCast]

lemma isPrimary_natCast {n : ℕ} (hn : 0 < n) : IsPrimary (n : QGold) := by
  have he1 : emb1 (n : QGold) = (n : ℝ) := by
    simp [emb1, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
  have he2 : emb2 (n : QGold) = (n : ℝ) := by
    simp [emb2, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨(isTP_iff_emb _).mpr ⟨by linarith, by linarith⟩, by linarith, ?_⟩
  rw [he1, he2]
  have hp4 : (1 : ℝ) < phi ^ 4 := one_lt_pow₀ one_lt_phi (by norm_num)
  nlinarith

/-- Any element of `QGold` whose norm is a rational prime is prime in `QGold`. -/
lemma prime_of_prime_qnorm {p : QGold} (hp : Nat.Prime (qnorm p)) : Prime p := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨(qnorm_eq_one_iff p).not.mp hp.ne_one, fun a b hab => ?_⟩
  have hmul : qnorm p = qnorm a * qnorm b := by rw [hab, qnorm_mul]
  rcases hp.eq_one_or_self_of_dvd (qnorm a) ⟨qnorm b, hmul⟩ with h1 | hself
  · left; exact (qnorm_eq_one_iff a).mp h1
  · right
    have hb1 : qnorm b = 1 := by
      rw [hself] at hmul; exact Nat.eq_of_mul_eq_mul_left hp.pos (hmul.symm.trans (mul_one _).symm)
    exact (qnorm_eq_one_iff b).mp hb1

/-- The ramified primary prime above `5`: `pi5 = toPrimary ⟨-1, 2⟩`, with `qnorm pi5 = 5`. -/
def pi5 : QGold := toPrimary ⟨-1, 2⟩

lemma qnorm_pi5 : qnorm pi5 = 5 := by
  unfold pi5; rw [qnorm_toPrimary]; unfold qnorm
  have h : (⟨-1, 2⟩ : QGold).norm = -5 := by simp [QuadraticAlgebra.norm_def]
  rw [h]; decide

lemma isPrimary_pi5 : IsPrimary pi5 :=
  toPrimary_isPrimary (by intro h; have := congrArg QuadraticAlgebra.im h; simp at this)

lemma prime_pi5 : Prime pi5 := prime_of_prime_qnorm (by rw [qnorm_pi5]; decide)

lemma associated_pi5_sq_five : Associated (pi5 ^ 2) (5 : QGold) := by
  have hsq : (⟨-1, 2⟩ : QGold) ^ 2 = (5 : QGold) := by
    ext <;> simp [sq]
  rw [← hsq]
  exact associated_pow_of_associated (toPrimary_associated ⟨-1, 2⟩) 2

private lemma not_isSquare_two_zmod5 : ¬ IsSquare (2 : ZMod 5) := by decide
private lemma not_isSquare_three_zmod5 : ¬ IsSquare (3 : ZMod 5) := by decide

/-- For primes `q ≡ 2, 3 (mod 5)`, no element of `QGold` has `qnorm z = q`. -/
lemma qnorm_ne_of_mod_five_two_or_three {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 5 = 2 ∨ Nat.mod q 5 = 3) (z : QGold) : qnorm z ≠ q := by
  by_cases hq2 : q = 2
  · subst hq2; exact qnorm_ne_two z
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  intro hqn
  have hmod' : q % 5 = 2 ∨ q % 5 = 3 := hmod
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  -- 4 * z.norm = (2*z.re + z.im)^2 - 5 * z.im^2, and q ∣ z.norm
  have hqdvd : (q : ℤ) ∣ z.norm := by
    have hna : z.norm.natAbs = q := hqn
    rcases Int.natAbs_eq z.norm with h | h
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  have hdef : (2 * z.re + z.im) ^ 2 - 5 * z.im ^ 2 = 4 * z.norm := by
    rw [QuadraticAlgebra.norm_def]; ring
  have hq_not_im : ¬ (q : ℤ) ∣ z.im := by
    intro him
    have h2 : (q : ℤ) ∣ (2 * z.re + z.im) ^ 2 := by
      have h1 : (q : ℤ) ∣ 4 * z.norm + 5 * z.im ^ 2 :=
        dvd_add (dvd_mul_of_dvd_right hqdvd 4) (dvd_mul_of_dvd_right (dvd_pow him (by norm_num)) 5)
      have : (2 * z.re + z.im) ^ 2 = 4 * z.norm + 5 * z.im ^ 2 := by linarith
      rwa [this]
    have hqprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hsum : (q : ℤ) ∣ 2 * z.re + z.im := hqprimeZ.dvd_of_dvd_pow h2
    have h2re : (q : ℤ) ∣ 2 * z.re := by
      rcases hsum with ⟨k1, hk1⟩; rcases him with ⟨k2, hk2⟩
      exact ⟨k1 - k2, by linear_combination hk1 - hk2⟩
    have hre : (q : ℤ) ∣ z.re := by
      rcases hqprimeZ.dvd_or_dvd h2re with hq2' | hre'
      · exfalso
        have hqd2 : q ∣ 2 := Int.ofNat_dvd.mp hq2'
        have hle2 := Nat.le_of_dvd (by decide) hqd2
        have hge2 := hq.two_le
        omega
      · exact hre'
    have hq2_dvd : (q : ℤ) ^ 2 ∣ z.norm := by
      rcases hre with ⟨a, ha⟩; rcases him with ⟨b, hb⟩
      refine ⟨a ^ 2 + a * b - b ^ 2, ?_⟩
      rw [QuadraticAlgebra.norm_def, ha, hb]; ring
    have hq2_nat : q ^ 2 ∣ qnorm z := by
      unfold qnorm; exact Int.ofNat_dvd_left.mp (by push_cast; exact hq2_dvd)
    rw [hqn] at hq2_nat
    have := Nat.le_of_dvd hq.pos hq2_nat
    nlinarith [hq.two_le]
  -- So 5 is a square in ZMod q!
  have him_ne : (z.im : ZMod q) ≠ 0 := by
    intro h0; exact hq_not_im ((ZMod.intCast_zmod_eq_zero_iff_dvd z.im q).mp h0)
  have hsq_q : IsSquare (5 : ZMod q) := by
    refine ⟨((2 * z.re + z.im : ℤ) : ZMod q) * (z.im : ZMod q)⁻¹, ?_⟩
    have hmod_q : ((2 * z.re + z.im : ℤ) : ZMod q) ^ 2 - 5 * (z.im : ZMod q) ^ 2 = 0 := by
      have hc := congrArg (Int.cast (R := ZMod q)) hdef
      push_cast at hc
      have h0 : (z.norm : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z.norm q).mpr hqdvd
      rw [h0, mul_zero] at hc
      have hcast : ((2 * z.re + z.im : ℤ) : ZMod q) = 2 * (z.re : ZMod q) + (z.im : ZMod q) := by push_cast; rfl
      rw [hcast]; exact hc
    have h5 : (5 : ZMod q) * (z.im : ZMod q) ^ 2 = ((2 * z.re + z.im : ℤ) : ZMod q) ^ 2 := by
      linear_combination -hmod_q
    rw [← sq]
    field_simp [him_ne]
    linear_combination h5
  have hq_ne5 : q ≠ 5 := by omega
  have hleg_q : legendreSym q 5 = 1 := by
    rw [legendreSym.eq_one_iff]
    · simpa using hsq_q
    · intro h0
      have hdvd5 : (q : ℤ) ∣ 5 := (ZMod.intCast_zmod_eq_zero_iff_dvd 5 q).mp h0
      have hdvd5' : q ∣ 5 := Int.ofNat_dvd.mp hdvd5
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd5' with h1 | h5'
      · exact hq.ne_one h1
      · exact hq_ne5 h5'
  have hqr := legendreSym.quadratic_reciprocity (p := q) (q := 5) hq2 (by decide) hq_ne5
  have h5mod4 : (5 / 2 : ℕ) = 2 := by decide
  rw [h5mod4] at hqr
  have hpow1 : (-1 : ℤ) ^ (q / 2 * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
  rw [hpow1] at hqr
  have hleg5_eq : legendreSym 5 q = 1 := by
    have h1 := hqr
    have hleg_q' : legendreSym q ((5 : ℕ) : ℤ) = 1 := hleg_q
    rw [hleg_q', mul_one] at h1
    exact h1
  -- So legendreSym 5 q = 1, hence q is a square mod 5!
  have hsq5 : IsSquare ((q : ℤ) : ZMod 5) := (legendreSym.eq_one_iff 5 (by
    intro h0
    have hd : (5 : ℤ) ∣ (q : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) 5).mp h0
    have hd' : 5 ∣ q := Int.ofNat_dvd.mp hd
    have : q % 5 = 0 := Nat.mod_eq_zero_of_dvd hd'
    omega)).mp hleg5_eq
  have hcast5 : ((q : ℤ) : ZMod 5) = ((q % 5 : ℕ) : ZMod 5) := by
    push_cast
    have h := Nat.div_add_mod q 5
    calc (q : ZMod 5) = ((5 * (q / 5) + q % 5 : ℕ) : ZMod 5) := by rw [h]
      _ = ((5 : ℕ) : ZMod 5) * ((q / 5 : ℕ) : ZMod 5) + ((q % 5 : ℕ) : ZMod 5) := by push_cast; ring
      _ = ((q % 5 : ℕ) : ZMod 5) := by rw [ZMod.natCast_self 5, zero_mul, zero_add]
  rw [hcast5] at hsq5
  rcases hmod' with h2 | h3
  · exact not_isSquare_two_zmod5 (by simpa [h2] using hsq5)
  · exact not_isSquare_three_zmod5 (by simpa [h3] using hsq5)

/-- Inert rational primes `q ≡ 2, 3 (mod 5)` remain prime in `QGold`. -/
lemma prime_natCast_of_mod_five_two_or_three {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 5 = 2 ∨ Nat.mod q 5 = 3) : Prime (q : QGold) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨by rw [← qnorm_eq_one_iff, qnorm_natCast]; nlinarith [hq.two_le], fun a b hab => ?_⟩
  have hmul : q ^ 2 = qnorm a * qnorm b := by rw [← qnorm_natCast, hab, qnorm_mul]
  rcases (Nat.dvd_prime_pow hq).mp ⟨qnorm b, hmul⟩ with ⟨i, hi, ha⟩
  interval_cases i
  · left; exact (qnorm_eq_one_iff a).mp (by simpa using ha)
  · exfalso; exact qnorm_ne_of_mod_five_two_or_three hq hmod a (by simpa using ha)
  · right
    rw [ha] at hmul
    have hb1 : qnorm b = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 2) (hmul.symm.trans (mul_one _).symm)
    exact (qnorm_eq_one_iff b).mp hb1

/-- Split rational primes `q ≡ 1, 4 (mod 5)` have exactly two distinct primary primes of norm `q`. -/
lemma exists_two_primary_primes_of_split {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 5 = 1 ∨ Nat.mod q 5 = 4) :
    ∃ p1 p2 : QGold, p1 ≠ p2 ∧ IsPrimary p1 ∧ Prime p1 ∧ qnorm p1 = q ∧
      IsPrimary p2 ∧ Prime p2 ∧ qnorm p2 = q ∧ Associated (p1 * p2) (q : QGold) ∧
      ∀ p : QGold, IsPrimary p → Prime p → qnorm p = q → p = p1 ∨ p = p2 := by
  have hmod' : q % 5 = 1 ∨ q % 5 = 4 := hmod
  have hq2 : q ≠ 2 := by omega
  have hq5 : q ≠ 5 := by omega
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsq5 : IsSquare ((q : ℤ) : ZMod 5) := by
    have hcast5 : ((q : ℤ) : ZMod 5) = ((q % 5 : ℕ) : ZMod 5) := by
      push_cast
      have h := Nat.div_add_mod q 5
      calc (q : ZMod 5) = ((5 * (q / 5) + q % 5 : ℕ) : ZMod 5) := by rw [h]
        _ = ((5 : ℕ) : ZMod 5) * ((q / 5 : ℕ) : ZMod 5) + ((q % 5 : ℕ) : ZMod 5) := by push_cast; ring
        _ = ((q % 5 : ℕ) : ZMod 5) := by rw [ZMod.natCast_self 5, zero_mul, zero_add]
    rw [hcast5]
    rcases hmod' with h1 | h4
    · rw [h1]; exact ⟨1, by norm_num⟩
    · rw [h4]; exact ⟨2, by norm_num⟩
  have hleg5 : legendreSym 5 q = 1 := by
    rw [legendreSym.eq_one_iff]
    · exact hsq5
    · intro h0
      have hd : (5 : ℤ) ∣ (q : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) 5).mp h0
      have : q % 5 = 0 := Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hd)
      omega
  have hqr := legendreSym.quadratic_reciprocity (p := q) (q := 5) hq2 (by decide) hq5
  have h5mod4 : (5 / 2 : ℕ) = 2 := by decide
  rw [h5mod4] at hqr
  have hpow1 : (-1 : ℤ) ^ (q / 2 * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
  rw [hpow1, hleg5, one_mul] at hqr
  have hsq_q : IsSquare (5 : ZMod q) := by
    have h := (legendreSym.eq_one_iff q (by
      intro h0
      have hd : (q : ℤ) ∣ 5 := (ZMod.intCast_zmod_eq_zero_iff_dvd 5 q).mp h0
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (Int.ofNat_dvd.mp hd) with h1 | h5'
      · exact hq.ne_one h1
      · exact hq5 h5')).mp hqr
    simpa using h
  rcases hsq_q with ⟨r0, hr0⟩
  set t0 : ℤ := (r0.val : ℤ)
  set t : ℤ := if t0 % 2 = 0 then t0 + (q : ℤ) else t0
  have ht_odd : t % 2 = 1 := by
    have hqodd : (q : ℤ) % 2 = 1 := by
      have := hq.eq_two_or_odd.resolve_left hq2; omega
    dsimp [t]; split_ifs <;> omega
  set a : ℤ := (t - 1) / 2
  have h2a1 : 2 * a + 1 = t := by dsimp [a]; omega
  have ht_sq : (q : ℤ) ∣ t ^ 2 - 5 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have ht_eq : (t : ZMod q) = r0 := by
      dsimp [t, t0]; split_ifs
      · simp
      · simp
    rw [ht_eq, sq, ← hr0, sub_self]
  have ha_norm : (q : ℤ) ∣ (⟨a, 1⟩ : QGold).norm := by
    have h4 : 4 * (⟨a, 1⟩ : QGold).norm = t ^ 2 - 5 := by
      rw [QuadraticAlgebra.norm_def, ← h2a1]; ring
    have hq4 : (q : ℤ) ∣ 4 * (⟨a, 1⟩ : QGold).norm := h4 ▸ ht_sq
    have hqpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hqpZ.dvd_or_dvd hq4 with hq4' | hok
    · exfalso
      have : q ∣ 4 := Int.ofNat_dvd.mp hq4'
      have := Nat.le_of_dvd (by decide) this
      have hqodd := hq.eq_two_or_odd.resolve_left hq2
      have hge2 := hq.two_le
      omega
    · exact hok
  -- So (q : QGold) is NOT prime, because it divides ⟨a, 1⟩ * star ⟨a, 1⟩ but neither factor!
  have hq_not_prime : ¬ Prime (q : QGold) := by
    intro hqp
    have hdvd : (q : QGold) ∣ (⟨a, 1⟩ : QGold) * star ⟨a, 1⟩ := by
      rw [qgold_mul_star]
      rcases ha_norm with ⟨k, hk⟩
      exact ⟨(k : QGold), by exact_mod_cast hk⟩
    rcases hqp.dvd_or_dvd hdvd with h1 | h2
    · rcases (natCast_dvd_iff.mp h1).2 with ⟨k, hk⟩
      simp at hk
      have : q ∣ 1 := Int.ofNat_dvd.mp ⟨k, hk⟩
      exact hq.ne_one (Nat.dvd_one.mp this)
    · rcases (natCast_dvd_iff.mp h2).2 with ⟨k, hk⟩
      simp at hk
      have : (q : ℤ) ∣ 1 := ⟨-k, by linarith⟩
      exact hq.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp this))
  have hq_ne0 : (q : QGold) ≠ 0 := by
    intro h; have := congrArg qnorm h; rw [qnorm_natCast, qnorm_zero] at this; nlinarith [hq.pos]
  have hq_nu : ¬ IsUnit (q : QGold) := by
    rw [← qnorm_eq_one_iff, qnorm_natCast]; nlinarith [hq.two_le]
  obtain ⟨p0, hp0_irr, hp0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hq_nu hq_ne0
  have hp0 : Prime p0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp0_irr
  set p1 : QGold := toPrimary p0
  have hp1_prim : IsPrimary p1 := toPrimary_isPrimary hp0.ne_zero
  have hp1 : Prime p1 := (toPrimary_associated p0).prime_iff.mpr hp0
  have hp1_dvd : p1 ∣ (q : QGold) := (toPrimary_associated p0).dvd_iff_dvd_left.mpr hp0_dvd
  have hp1_norm : qnorm p1 = q := by
    have hdvd_n : qnorm p1 ∣ q ^ 2 := by rw [← qnorm_natCast]; exact qnorm_dvd_of_dvd hp1_dvd
    rcases (Nat.dvd_prime_pow hq).mp hdvd_n with ⟨i, hi, hqn⟩
    interval_cases i
    · exfalso; exact hp1.not_isUnit ((qnorm_eq_one_iff p1).mp (by simpa using hqn))
    · simpa using hqn
    · exfalso
      rcases hp1_dvd with ⟨c, hc⟩
      have hc1 : qnorm c = 1 := by
        have h1 := congrArg qnorm hc
        rw [qnorm_natCast, qnorm_mul, hqn] at h1
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 2) (h1.symm.trans (mul_one _).symm)
      have hass : Associated p1 (q : QGold) := ⟨((qnorm_eq_one_iff c).mp hc1).unit, by
        rw [IsUnit.unit_spec, hc]⟩
      exact hq_not_prime (hass.prime_iff.mp hp1)
  set p2 : QGold := toPrimary (star p1)
  have hstar_ne0 : star p1 ≠ 0 := fun h0 => hp1.ne_zero (by have := congrArg star h0; simpa using this)
  have hp2_prim : IsPrimary p2 := toPrimary_isPrimary hstar_ne0
  have hp2_norm : qnorm p2 = q := by rw [qnorm_toPrimary, qnorm_star, hp1_norm]
  have hp2 : Prime p2 := prime_of_prime_qnorm (hp2_norm ▸ hq)
  have hass_mul : Associated (p1 * p2) (q : QGold) := by
    have h1 : Associated (p1 * p2) (p1 * star p1) :=
      (Associated.refl p1).mul_mul (toPrimary_associated (star p1))
    rw [qgold_mul_star] at h1
    have h2 : Associated (p1.norm : QGold) (q : QGold) := by
      have hna : p1.norm.natAbs = q := hp1_norm
      rcases Int.natAbs_eq p1.norm with h | h
      · have heq : (p1.norm : QGold) = (q : QGold) := by
          have : p1.norm = (q : ℤ) := by omega
          rw [this, Int.cast_natCast]
        rw [heq]
      · have heq : (p1.norm : QGold) = -(q : QGold) := by
          have : p1.norm = -(q : ℤ) := by omega
          rw [this, Int.cast_neg, Int.cast_natCast]
        rw [heq]
        exact ⟨(isUnit_one.neg).unit, by simp⟩
    exact h1.trans h2
  have hne12 : p1 ≠ p2 := by
    intro heq
    have hass_star : Associated p1 (star p1) := by
      have h1 : Associated p2 (star p1) := toPrimary_associated (star p1)
      exact Eq.subst (motive := fun x => Associated x (star p1)) heq.symm h1
    have hp1_dvd_star : p1 ∣ star p1 := hass_star.dvd
    have hp1_add : p1 ∣ p1 + star p1 := dvd_add (dvd_refl p1) hp1_dvd_star
    have hp1_sub : p1 ∣ p1 - star p1 := dvd_sub (dvd_refl p1) hp1_dvd_star
    have hadd_eq : p1 + star p1 = ((2 * p1.re + p1.im : ℤ) : QGold) := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_star, QuadraticAlgebra.re_intCast, Int.cast_id]; ring
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_star, QuadraticAlgebra.im_intCast]; ring
    have hsub_eq : p1 - star p1 = (⟨-1, 2⟩ : QGold) * (p1.im : QGold) := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_star, QuadraticAlgebra.re_mul,
          QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id]; ring
      · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_star, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id]; ring
    have hq_tr : q ∣ (2 * p1.re + p1.im).natAbs ^ 2 := by
      have h := qnorm_dvd_of_dvd (hadd_eq ▸ hp1_add)
      rw [hp1_norm] at h
      have hgn : qnorm ((2 * p1.re + p1.im : ℤ) : QGold) = (2 * p1.re + p1.im).natAbs ^ 2 := by
        unfold qnorm
        have hn : (((2 * p1.re + p1.im : ℤ) : QGold)).norm = (2 * p1.re + p1.im) ^ 2 := by
          simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id]
          ring
        rw [hn, Int.natAbs_pow]
      rwa [hgn] at h
    have hq_im5 : q ∣ 5 * p1.im.natAbs ^ 2 := by
      have h := qnorm_dvd_of_dvd (hsub_eq ▸ hp1_sub)
      rw [hp1_norm, qnorm_mul] at h
      have hgn5 : qnorm (⟨-1, 2⟩ : QGold) = 5 := by rw [← qnorm_toPrimary]; exact qnorm_pi5
      have hgn_im : qnorm (p1.im : QGold) = p1.im.natAbs ^ 2 := by
        unfold qnorm
        have hn : ((p1.im : QGold)).norm = p1.im ^ 2 := by
          simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id]
          ring
        rw [hn, Int.natAbs_pow]
      rwa [hgn5, hgn_im] at h
    have hq_im : q ∣ p1.im.natAbs := by
      rcases hq.dvd_mul.mp hq_im5 with h5 | him2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5) hq5
      · exact hq.dvd_of_dvd_pow him2
    have hq_tr1 : q ∣ (2 * p1.re + p1.im).natAbs := hq.dvd_of_dvd_pow hq_tr
    have hq_imZ : (q : ℤ) ∣ p1.im := Int.ofNat_dvd_left.mpr hq_im
    have hq_trZ : (q : ℤ) ∣ 2 * p1.re + p1.im := Int.ofNat_dvd_left.mpr hq_tr1
    have hq_2re : (q : ℤ) ∣ 2 * p1.re := by
      rcases hq_trZ with ⟨k1, hk1⟩; rcases hq_imZ with ⟨k2, hk2⟩
      exact ⟨k1 - k2, by linear_combination hk1 - hk2⟩
    have hq_reZ : (q : ℤ) ∣ p1.re := by
      have hqpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      rcases hqpZ.dvd_or_dvd hq_2re with hq2' | hok
      · exfalso
        have hle2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hq2')
        exact hq2 (le_antisymm hle2 hq.two_le)
      · exact hok
    have hqdvd_p1 : (q : QGold) ∣ p1 := natCast_dvd_iff.mpr ⟨hq_reZ, hq_imZ⟩
    have hq2_le : q ^ 2 ≤ q := by
      have hle := qnorm_le_of_dvd hp1.ne_zero hqdvd_p1
      rwa [qnorm_natCast, hp1_norm] at hle
    nlinarith [hq.two_le]
  refine ⟨p1, p2, hne12, hp1_prim, hp1, hp1_norm, hp2_prim, hp2, hp2_norm, hass_mul, ?_⟩
  intro p hp_prim hp hpn
  have hp_dvd_q : p ∣ (q : QGold) := by
    have h1 : p ∣ ((qnorm p : ℕ) : QGold) := dvd_natCast_qnorm p
    rwa [hpn] at h1
  have hp_dvd_mul : p ∣ p1 * p2 := hass_mul.dvd_iff_dvd_right.mpr hp_dvd_q
  rcases hp.dvd_or_dvd hp_dvd_mul with h1 | h2
  · left
    rw [← toPrimary_eq_of_isPrimary hp_prim, ← toPrimary_eq_of_isPrimary hp1_prim, toPrimary_eq_iff_associated]
    exact associated_of_prime_dvd_prime hp hp1 h1
  · right
    rw [← toPrimary_eq_of_isPrimary hp_prim, ← toPrimary_eq_of_isPrimary hp2_prim, toPrimary_eq_iff_associated]
    exact associated_of_prime_dvd_prime hp hp2 h2

/-- Dichotomy for primary primes in `QGold`: either `p = pi5`, `qnorm p` is a split prime, or `p = (q : QGold)` is inert. -/
lemma primaryPrime_dichotomy {p : QGold} (hp1 : IsPrimary p) (hp2 : Prime p) :
    p = pi5 ∨
    (Nat.Prime (qnorm p) ∧ (Nat.mod (qnorm p) 5 = 1 ∨ Nat.mod (qnorm p) 5 = 4)) ∨
    (∃ q : ℕ, Nat.Prime q ∧ (Nat.mod q 5 = 2 ∨ Nat.mod q 5 = 3) ∧ p = (q : QGold)) := by
  have h4 : 4 ≤ qnorm p := four_le_qnorm_of_prime hp2
  -- p divides (qnorm p : QGold), so p divides some rational prime factor q of qnorm p
  have hex_q : ∃ q : ℕ, Nat.Prime q ∧ p ∣ (q : QGold) := by
    suffices h : ∀ n : ℕ, 1 ≤ n → p ∣ (n : QGold) → ∃ q : ℕ, Nat.Prime q ∧ p ∣ (q : QGold) from
      h (qnorm p) (by omega) (dvd_natCast_qnorm p)
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hdvd
      by_cases hn1 : n = 1
      · subst hn1; simp at hdvd; exact absurd (isUnit_of_dvd_one hdvd) hp2.not_isUnit
      set q := n.minFac
      have hq : Nat.Prime q := Nat.minFac_prime hn1
      have hqn : q ∣ n := Nat.minFac_dvd n
      rcases hqn with ⟨m, hm⟩
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      have hdvd' : p ∣ (q : QGold) * (m : QGold) := by rw [← Nat.cast_mul, ← hm]; exact hdvd
      rcases hp2.dvd_or_dvd hdvd' with h1 | h2
      · exact ⟨q, hq, h1⟩
      · have hm_lt : m < n := by
          have := hq.two_le; nlinarith
        exact ih m hm_lt hm_pos h2
  rcases hex_q with ⟨q, hq, hpq⟩
  by_cases hq5 : q = 5
  · subst hq5
    left
    have hp_dvd : p ∣ pi5 ^ 2 := associated_pi5_sq_five.dvd_iff_dvd_right.mpr hpq
    have hass := associated_of_prime_dvd_prime hp2 prime_pi5 (hp2.dvd_of_dvd_pow hp_dvd)
    rw [← toPrimary_eq_of_isPrimary hp1, ← toPrimary_eq_of_isPrimary isPrimary_pi5, toPrimary_eq_iff_associated]
    exact hass
  · have hmod_cases : (Nat.mod q 5 = 1 ∨ Nat.mod q 5 = 4) ∨ (Nat.mod q 5 = 2 ∨ Nat.mod q 5 = 3) := by
      have hlt : q % 5 < 5 := Nat.mod_lt q (by decide : 0 < 5)
      have hne0 : q % 5 ≠ 0 := by
        intro h0
        have h5q : 5 ∣ q := Nat.dvd_of_mod_eq_zero h0
        exact hq5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp h5q).symm
      change (q % 5 = 1 ∨ q % 5 = 4) ∨ (q % 5 = 2 ∨ q % 5 = 3)
      omega
    rcases hmod_cases with hsplit | hinert
    · right; left
      obtain ⟨p1, p2, _, hp1_prim, hp1p, hgn1, hp2_prim, hp2p, hgn2, hass_mul, _⟩ :=
        exists_two_primary_primes_of_split hq hsplit
      have hdvd_mul : p ∣ p1 * p2 := hass_mul.dvd_iff_dvd_right.mpr hpq
      rcases hp2.dvd_or_dvd hdvd_mul with h1 | h2
      · have hgn : qnorm p = q := by
          rw [qnorm_eq_of_associated (associated_of_prime_dvd_prime hp2 hp1p h1), hgn1]
        rw [hgn]; exact ⟨hq, hsplit⟩
      · have hgn : qnorm p = q := by
          rw [qnorm_eq_of_associated (associated_of_prime_dvd_prime hp2 hp2p h2), hgn2]
        rw [hgn]; exact ⟨hq, hsplit⟩
    · right; right
      have hqp : Prime (q : QGold) := prime_natCast_of_mod_five_two_or_three hq hinert
      have hass := associated_of_prime_dvd_prime hp2 hqp hpq
      refine ⟨q, hq, hinert, ?_⟩
      rw [← toPrimary_eq_of_isPrimary hp1, ← toPrimary_eq_of_isPrimary (isPrimary_natCast hq.pos),
        toPrimary_eq_iff_associated]
      exact hass

/-! ### Section 3: Dedekind zeta factorization `qRepCount n = chi5.zetaMul n` and `qZeta` -/

/-- Set of primary elements of norm `n`. -/
def qPrimaryNormSet (n : ℕ) : Finset QGold :=
  (qPrimaryBall n).filter (fun z => qnorm z = n)

lemma mem_qPrimaryNormSet {n : ℕ} {z : QGold} :
    z ∈ qPrimaryNormSet n ↔ IsPrimary z ∧ qnorm z = n := by
  simp only [qPrimaryNormSet, Finset.mem_filter, mem_qPrimaryBall]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩

/-- Number of primary elements of norm `n` in `QGold`. -/
def qRepCount (n : ℕ) : ℕ := (qPrimaryNormSet n).card

lemma qPrimaryNormSet_zero : qPrimaryNormSet 0 = ∅ := by
  ext z; simp only [mem_qPrimaryNormSet, Finset.notMem_empty, iff_false, not_and]
  intro hp h0; exact hp.ne_zero ((qnorm_eq_zero_iff z).mp h0)

lemma qRepCount_zero : qRepCount 0 = 0 := by simp [qRepCount, qPrimaryNormSet_zero]

lemma qPrimaryNormSet_one : qPrimaryNormSet 1 = {1} := by
  ext z; simp only [mem_qPrimaryNormSet, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1⟩
    have hu : IsUnit z := (qnorm_eq_one_iff z).mp h1
    rcases hu with ⟨u, rfl⟩
    rw [← toPrimary_eq_of_isPrimary hp, ← toPrimary_one, toPrimary_eq_iff_associated]
    exact ⟨u⁻¹, by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
  · rintro rfl; exact ⟨isPrimary_one, qnorm_one⟩

lemma qRepCount_one : qRepCount 1 = 1 := by simp [qRepCount, qPrimaryNormSet_one]

lemma sum_qPrimaryBall_eq_sum_norm {M : Type*} [AddCommMonoid M] (X : ℕ) (f : QGold → M) :
    ∑ z ∈ qPrimaryBall X, f z = ∑ n ∈ Finset.Icc 1 X, ∑ z ∈ qPrimaryNormSet n, f z := by
  have hfib : ∑ z ∈ qPrimaryBall X, f z =
      ∑ n ∈ Finset.Icc 1 X, ∑ z ∈ (qPrimaryBall X).filter (fun z => qnorm z = n), f z := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun z hz => ?_) _
    exact Finset.mem_Icc.mpr ⟨(qnorm_pos_iff z).mpr (mem_qPrimaryBall.mp hz).1.ne_zero,
      (mem_qPrimaryBall.mp hz).2⟩
  rw [hfib]
  refine Finset.sum_congr rfl fun n hn => ?_
  congr 1; ext z
  simp only [Finset.mem_filter, mem_qPrimaryBall, mem_qPrimaryNormSet]
  have hle := (Finset.mem_Icc.mp hn).2
  exact ⟨fun ⟨⟨hp, _⟩, heq⟩ => ⟨hp, heq⟩, fun ⟨hp, heq⟩ => ⟨⟨hp, heq ▸ hle⟩, heq⟩⟩

lemma card_qPrimaryBall_eq_sum_qRepCount (X : ℕ) :
    (qPrimaryBall X).card = ∑ n ∈ Finset.Icc 1 X, qRepCount n := by
  simpa [qRepCount] using sum_qPrimaryBall_eq_sum_norm X (fun _ => (1 : ℕ))

lemma isCoprime_of_coprime_qnorm {x y : QGold} (h : Nat.Coprime (qnorm x) (qnorm y)) :
    IsCoprime x y := by
  by_cases hx : x = 0
  · subst hx; rw [qnorm_zero, Nat.coprime_zero_left] at h
    rcases (qnorm_eq_one_iff y).mp h with ⟨u, hu⟩
    exact ⟨0, (u⁻¹ : QGoldˣ), by rw [← hu, zero_mul, zero_add, ← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
  by_cases hy : y = 0
  · subst hy; rw [qnorm_zero, Nat.coprime_zero_right] at h
    rcases (qnorm_eq_one_iff x).mp h with ⟨u, hu⟩
    exact ⟨(u⁻¹ : QGoldˣ), 0, by rw [← hu, zero_mul, add_zero, ← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
  let g := EuclideanDomain.gcd x y
  have hg0 : g ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left x y))
  have hgu : IsUnit g := by
    rw [← qnorm_eq_one_iff]
    have hd1 : qnorm g ∣ qnorm x := qnorm_dvd_of_dvd (EuclideanDomain.gcd_dvd_left x y)
    have hd2 : qnorm g ∣ qnorm y := qnorm_dvd_of_dvd (EuclideanDomain.gcd_dvd_right x y)
    exact Nat.dvd_one.mp (h.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  rcases hgu with ⟨u, hu⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab x y
  refine ⟨((u⁻¹ : QGoldˣ) : QGold) * EuclideanDomain.gcdA x y,
          ((u⁻¹ : QGoldˣ) : QGold) * EuclideanDomain.gcdB x y, ?_⟩
  calc ((u⁻¹ : QGoldˣ) : QGold) * EuclideanDomain.gcdA x y * x +
        ((u⁻¹ : QGoldˣ) : QGold) * EuclideanDomain.gcdB x y * y
      = ((u⁻¹ : QGoldˣ) : QGold) * g := by dsimp [g]; rw [hbez]; ring
    _ = ((u⁻¹ : QGoldˣ) : QGold) * (u : QGold) := by rw [hu]
    _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

lemma qRepCount_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    qRepCount (a * b) = qRepCount a * qRepCount b := by
  by_cases ha : a = 0
  · subst ha; simp [qRepCount_zero]
  by_cases hb : b = 0
  · subst hb; simp [qRepCount_zero]
  unfold qRepCount
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => toPrimary (p.1 * p.2)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rcases mem_qPrimaryNormSet.mp h1 with ⟨hp1, hn1⟩
    rcases mem_qPrimaryNormSet.mp h2 with ⟨hp2, hn2⟩
    refine mem_qPrimaryNormSet.mpr ⟨toPrimary_isPrimary (mul_ne_zero hp1.ne_zero hp2.ne_zero), ?_⟩
    rw [qnorm_toPrimary, qnorm_mul, hn1, hn2]
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_product.mp hp1 with ⟨h1a, h1b⟩
    rcases Finset.mem_product.mp hp2 with ⟨h2a, h2b⟩
    rcases mem_qPrimaryNormSet.mp h1a with ⟨hp1a, hn1a⟩
    rcases mem_qPrimaryNormSet.mp h1b with ⟨hp1b, hn1b⟩
    rcases mem_qPrimaryNormSet.mp h2a with ⟨hp2a, hn2a⟩
    rcases mem_qPrimaryNormSet.mp h2b with ⟨hp2b, hn2b⟩
    have hass : Associated (p1.1 * p1.2) (p2.1 * p2.2) := toPrimary_eq_iff_associated.mp heq
    have hc12 : IsCoprime p1.1 p2.2 := isCoprime_of_coprime_qnorm (by rw [hn1a, hn2b]; exact hcop)
    have hc21 : IsCoprime p2.1 p1.2 := isCoprime_of_coprime_qnorm (by rw [hn2a, hn1b]; exact hcop)
    have hd1 : p1.1 ∣ p2.1 := hc12.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hass.dvd)
    have hd2 : p2.1 ∣ p1.1 := hc21.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hass.symm.dvd)
    have hx : p1.1 = p2.1 := by
      rw [← toPrimary_eq_of_isPrimary hp1a, ← toPrimary_eq_of_isPrimary hp2a, toPrimary_eq_iff_associated]
      exact associated_of_dvd_dvd hd1 hd2
    have hy : p1.2 = p2.2 := by
      rw [hx] at hass
      rcases hass with ⟨u, hu⟩
      have hass2 : Associated p1.2 p2.2 := ⟨u, mul_left_cancel₀ hp2a.ne_zero (by rw [← mul_assoc, hu])⟩
      rw [← toPrimary_eq_of_isPrimary hp1b, ← toPrimary_eq_of_isPrimary hp2b, toPrimary_eq_iff_associated]
      exact hass2
    exact Prod.ext hx hy
  · intro z hz
    rcases mem_qPrimaryNormSet.mp hz with ⟨hzp, hzn⟩
    have hzne := hzp.ne_zero
    let Sa := (qPrimeDivisors z).filter (fun p => qnorm p ∣ a)
    let Sb := (qPrimeDivisors z).filter (fun p => qnorm p ∣ b)
    have hpart : ∀ p ∈ qPrimeDivisors z, (qnorm p ∣ a ∧ ¬ qnorm p ∣ b) ∨ (qnorm p ∣ b ∧ ¬ qnorm p ∣ a) := by
      intro p hp
      have hp1 := ((mem_qPrimeDivisors hzne).mp hp).1
      have hp2 := ((mem_qPrimeDivisors hzne).mp hp).2.1
      have hdp : qnorm p ∣ a * b := hzn ▸ qnorm_dvd_of_dvd ((mem_qPrimeDivisors hzne).mp hp).2.2
      have h4 := four_le_qnorm_of_prime hp2
      have hnotboth : ¬ (qnorm p ∣ a ∧ qnorm p ∣ b) := by
        rintro ⟨hda, hdb⟩
        have h1 := Nat.dvd_gcd hda hdb
        rw [hcop.gcd_eq_one, Nat.dvd_one] at h1; omega
      rcases primaryPrime_dichotomy hp1 hp2 with rfl | ⟨hqp, _⟩ | ⟨q, hq, _, rfl⟩
      · rw [qnorm_pi5] at hdp hnotboth ⊢
        rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hdp with h1 | h2
        · left; exact ⟨h1, fun h => hnotboth ⟨h1, h⟩⟩
        · right; exact ⟨h2, fun h => hnotboth ⟨h, h2⟩⟩
      · rcases hqp.dvd_mul.mp hdp with h1 | h2
        · left; exact ⟨h1, fun h => hnotboth ⟨h1, h⟩⟩
        · right; exact ⟨h2, fun h => hnotboth ⟨h, h2⟩⟩
      · rw [qnorm_natCast] at hdp hnotboth ⊢
        rcases hq.dvd_mul.mp (dvd_trans (dvd_pow_self q (by norm_num)) hdp) with hqa | hqb
        · have hncb : Nat.Coprime (q ^ 2) b :=
            (hq.coprime_iff_not_dvd.mpr fun h => hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqa h)).pow_left 2
          have hda : q ^ 2 ∣ a := hncb.dvd_of_dvd_mul_right hdp
          left; exact ⟨hda, fun h => hnotboth ⟨hda, h⟩⟩
        · have hnca : Nat.Coprime (q ^ 2) a :=
            (hq.coprime_iff_not_dvd.mpr fun h => hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hqb)).pow_left 2
          have hdb : q ^ 2 ∣ b := hnca.dvd_of_dvd_mul_left hdp
          right; exact ⟨hdb, fun h => hnotboth ⟨h, hdb⟩⟩
    have hunion : Sa ∪ Sb = qPrimeDivisors z := by
      ext p; simp only [Sa, Sb, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        rcases h with ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hp
      · intro hp
        rcases hpart p hp with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl ⟨hp, h1⟩
        · exact Or.inr ⟨hp, h1⟩
    have hdisj : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]; intro p hpa hpb
      rcases hpart p (Finset.mem_filter.mp hpa).1 with ⟨_, hnb⟩ | ⟨_, hna⟩
      · exact hnb (Finset.mem_filter.mp hpb).2
      · exact hna (Finset.mem_filter.mp hpa).2
    let x := toPrimary (∏ p ∈ Sa, p ^ qVal z p)
    let y := toPrimary (∏ p ∈ Sb, p ^ qVal z p)
    have hxne : (∏ p ∈ Sa, p ^ qVal z p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ ((mem_qPrimeDivisors hzne).mp (Finset.mem_filter.mp hp).1).2.1.ne_zero
    have hyne : (∏ p ∈ Sb, p ^ qVal z p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ ((mem_qPrimeDivisors hzne).mp (Finset.mem_filter.mp hp).1).2.1.ne_zero
    have hxy : toPrimary (x * y) = z := by
      dsimp [x, y]
      rw [← toPrimary_mul, ← Finset.prod_union hdisj, hunion]
      exact (toPrimary_eq_iff_associated.mpr (associated_prod_qPrimeDivisors z hzne)).trans
        (toPrimary_eq_of_isPrimary hzp)
    have hgn_prod : qnorm x * qnorm y = a * b := by
      rw [← qnorm_mul, ← qnorm_toPrimary, hxy, hzn]
    have hcop_xb : Nat.Coprime (qnorm x) b := by
      dsimp [x]; rw [qnorm_toPrimary, qnorm_prod]
      exact Nat.Coprime.prod_left fun p hp =>
        by rw [qnorm_pow]; exact ((Finset.mem_filter.mp hp).2 |> fun hpa => Nat.Coprime.coprime_dvd_left hpa hcop).pow_left _
    have hcop_ya : Nat.Coprime (qnorm y) a := by
      dsimp [y]; rw [qnorm_toPrimary, qnorm_prod]
      exact Nat.Coprime.prod_left fun p hp =>
        by rw [qnorm_pow]; exact ((Finset.mem_filter.mp hp).2 |> fun hpb => Nat.Coprime.coprime_dvd_left hpb hcop.symm).pow_left _
    have hxa_le : qnorm x ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha)
      (hcop_xb.dvd_of_dvd_mul_right ⟨qnorm y, by linarith⟩)
    have hyb_le : qnorm y ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb)
      (hcop_ya.dvd_of_dvd_mul_left ⟨qnorm x, by linarith⟩)
    have hgnx : qnorm x = a := by
      by_contra hlt
      have : qnorm x < a := lt_of_le_of_ne hxa_le hlt
      have : qnorm x * qnorm y < a * b := by nlinarith [Nat.pos_of_ne_zero hb]
      omega
    have hgny : qnorm y = b := by
      rw [hgnx] at hgn_prod; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) hgn_prod
    refine ⟨(x, y), Finset.mem_product.mpr ⟨mem_qPrimaryNormSet.mpr ⟨toPrimary_isPrimary hxne, hgnx⟩,
      mem_qPrimaryNormSet.mpr ⟨toPrimary_isPrimary hyne, hgny⟩⟩, hxy⟩

private lemma chi5_zetaMul_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    chi5.zetaMul (q ^ k) = ∑ i ∈ Finset.range (k + 1), chi5 ((q ^ i : ℕ) : ZMod 5) := by
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.mul_apply]
  have hanti := Nat.sum_divisorsAntidiagonal' (n := q ^ k) (f := fun a b =>
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) a *
      (toArithmeticFunction (fun n : ℕ => chi5 (n : ZMod 5))) b)
  rw [hanti, Nat.divisors_prime_pow hq, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Function.Embedding.coeFn_mk]
  have hne1 : q ^ i ≠ 0 := pow_ne_zero i hq.ne_zero
  have hne2 : q ^ k / q ^ i ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hne1, Nat.le_of_dvd (pow_pos hq.pos k)
      (Nat.pow_dvd_pow q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))⟩
  have hzeta : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (q ^ k / q ^ i) = 1 := by
    simp [ArithmeticFunction.zeta_apply, hne2]
  have hchi : (toArithmeticFunction (fun n : ℕ => chi5 (n : ZMod 5))) (q ^ i) =
      chi5 ((q ^ i : ℕ) : ZMod 5) := by
    change (if q ^ i = 0 then 0 else chi5 ((q ^ i : ℕ) : ZMod 5)) = _
    rw [ite_eq_right hne1]
  rw [hzeta, hchi, one_mul]

private lemma qRepCount_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    (qRepCount (q ^ k) : ℂ) = chi5.zetaMul (q ^ k) := by
  rw [chi5_zetaMul_prime_pow hq k]
  by_cases hq5 : q = 5
  · subst hq5
    have hset : qPrimaryNormSet (5 ^ k) = {toPrimary (pi5 ^ k)} := by
      ext z; simp only [mem_qPrimaryNormSet, Finset.mem_singleton]
      constructor
      · rintro ⟨hzp, hzn⟩
        have hzne := hzp.ne_zero
        have hpf : qPrimeDivisors z ⊆ {pi5} := by
          intro p hp; rw [Finset.mem_singleton]
          have hp1 := ((mem_qPrimeDivisors hzne).mp hp).1
          have hp2 := ((mem_qPrimeDivisors hzne).mp hp).2.1
          have hdp : qnorm p ∣ 5 ^ k := hzn ▸ qnorm_dvd_of_dvd ((mem_qPrimeDivisors hzne).mp hp).2.2
          rcases primaryPrime_dichotomy hp1 hp2 with h1 | ⟨hqp, hq1⟩ | ⟨r, hrp, hr2, rfl⟩
          · exact h1
          · have h5e := (Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 5)).mp (hqp.dvd_of_dvd_pow hdp)
            rw [h5e] at hq1; rcases hq1 with h | h <;> exact absurd h (by decide)
          · rw [qnorm_natCast] at hdp
            have hre := (Nat.prime_dvd_prime_iff_eq hrp (by decide : Nat.Prime 5)).mp
              (hrp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by norm_num)) hdp))
            rw [hre] at hr2; rcases hr2 with h | h <;> exact absurd h (by decide)
        have hgn_val : qnorm z = 5 ^ qVal z pi5 := by
          rw [qnorm_eq_prod_qPrimeDivisors hzne]
          have h1 : ∏ p ∈ qPrimeDivisors z, qnorm p ^ qVal z p =
              ∏ p ∈ ({pi5} : Finset QGold), qnorm p ^ qVal z p :=
            Finset.prod_subset hpf fun p hp hnot => by
              rw [Finset.mem_singleton.mp hp] at hnot ⊢
              rw [qVal_eq_zero_of_not_mem hzne isPrimary_pi5 prime_pi5 hnot, pow_zero]
          rw [h1, Finset.prod_singleton, qnorm_pi5]
        have hk : qVal z pi5 = k := Nat.pow_right_injective (by norm_num : 1 < 5) (hgn_val.symm.trans hzn)
        have hprod : ∏ p ∈ qPrimeDivisors z, p ^ qVal z p = pi5 ^ k := by
          have h1 : ∏ p ∈ qPrimeDivisors z, p ^ qVal z p =
              ∏ p ∈ ({pi5} : Finset QGold), p ^ qVal z p :=
            Finset.prod_subset hpf fun p hp hnot => by
              rw [Finset.mem_singleton.mp hp] at hnot ⊢
              rw [qVal_eq_zero_of_not_mem hzne isPrimary_pi5 prime_pi5 hnot, pow_zero]
          rw [h1, Finset.prod_singleton, hk]
        have hass := associated_prod_qPrimeDivisors z hzne
        rw [hprod] at hass
        rw [← toPrimary_eq_of_isPrimary hzp, toPrimary_eq_iff_associated]
        exact hass.symm
      · rintro rfl
        refine ⟨toPrimary_isPrimary (pow_ne_zero k prime_pi5.ne_zero), ?_⟩
        rw [qnorm_toPrimary, qnorm_pow, qnorm_pi5]
    rw [qRepCount, hset, Finset.card_singleton, Nat.cast_one]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      have h5i : Nat.mod (5 ^ i) 5 = 0 := by
        cases i with
        | zero => exact absurd rfl hi
        | succ j => exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 (Nat.succ_ne_zero j))
      rw [chi5_apply_nat]; simp [h5i]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos k))
  · have hmod_cases : (Nat.mod q 5 = 1 ∨ Nat.mod q 5 = 4) ∨ (Nat.mod q 5 = 2 ∨ Nat.mod q 5 = 3) := by
      have hlt : q % 5 < 5 := Nat.mod_lt q (by decide : 0 < 5)
      have hne0 : q % 5 ≠ 0 := fun h0 =>
        hq5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      change (q % 5 = 1 ∨ q % 5 = 4) ∨ (q % 5 = 2 ∨ q % 5 = 3)
      omega
    rcases hmod_cases with hsplit | hinert
    · obtain ⟨p1, p2, hne12, hp1_prim, hp1, hgn1, hp2_prim, hp2, hgn2, _, huniq⟩ :=
        exists_two_primary_primes_of_split hq hsplit
      have hbij : (qPrimaryNormSet (q ^ k)).card = (Finset.range (k + 1)).card := by
        symm
        refine Finset.card_bij (fun j _ => toPrimary (p1 ^ j * p2 ^ (k - j))) ?_ ?_ ?_
        · intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hne : p1 ^ j * p2 ^ (k - j) ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ hp1.ne_zero) (pow_ne_zero _ hp2.ne_zero)
          refine mem_qPrimaryNormSet.mpr ⟨toPrimary_isPrimary hne, ?_⟩
          rw [qnorm_toPrimary, qnorm_mul, qnorm_pow, qnorm_pow, hgn1, hgn2, ← pow_add,
            Nat.add_sub_cancel' hjk]
        · intro j1 _ j2 _ heq
          have hne1 : p1 ^ j1 * p2 ^ (k - j1) ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ hp1.ne_zero) (pow_ne_zero _ hp2.ne_zero)
          have hne2 : p1 ^ j2 * p2 ^ (k - j2) ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ hp1.ne_zero) (pow_ne_zero _ hp2.ne_zero)
          have hv : ∀ j : ℕ, qVal (toPrimary (p1 ^ j * p2 ^ (k - j))) p1 = j := fun j => by
            rw [qVal_toPrimary (mul_ne_zero (pow_ne_zero _ hp1.ne_zero) (pow_ne_zero _ hp2.ne_zero)) hp1,
              qVal_mul (pow_ne_zero _ hp1.ne_zero) (pow_ne_zero _ hp2.ne_zero) hp1,
              qVal_pow hp1.ne_zero hp1, qVal_pow hp2.ne_zero hp1, qVal_self_of_prime hp1,
              qVal_prime_of_ne hp2_prim hp2 hp1_prim hp1 hne12.symm, mul_one, mul_zero, add_zero]
          rw [← hv j1, heq, hv j2]
        · intro z hz
          rcases mem_qPrimaryNormSet.mp hz with ⟨hzp, hzn⟩
          have hzne := hzp.ne_zero
          have hpf : qPrimeDivisors z ⊆ {p1, p2} := by
            intro p hp
            have hp_1 := ((mem_qPrimeDivisors hzne).mp hp).1
            have hp_2 := ((mem_qPrimeDivisors hzne).mp hp).2.1
            have hdp : qnorm p ∣ q ^ k := hzn ▸ qnorm_dvd_of_dvd ((mem_qPrimeDivisors hzne).mp hp).2.2
            have hgnp : qnorm p = q := by
              rcases primaryPrime_dichotomy hp_1 hp_2 with rfl | ⟨hqp, _⟩ | ⟨r, hrp, hr2, rfl⟩
              · rw [qnorm_pi5] at hdp
                exact absurd ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
                  ((by decide : Nat.Prime 5).dvd_of_dvd_pow hdp)).symm hq5
              · exact (Nat.prime_dvd_prime_iff_eq hqp hq).mp (hqp.dvd_of_dvd_pow hdp)
              · rw [qnorm_natCast] at hdp
                have hrq := (Nat.prime_dvd_prime_iff_eq hrp hq).mp
                  (hrp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by norm_num)) hdp))
                rw [hrq] at hr2; omega
            rcases huniq p hp_1 hp_2 hgnp with rfl | rfl <;> simp
          have hprod_eq : ∏ p ∈ qPrimeDivisors z, p ^ qVal z p = p1 ^ qVal z p1 * p2 ^ qVal z p2 := by
            have h1 : ∏ p ∈ qPrimeDivisors z, p ^ qVal z p =
                ∏ p ∈ ({p1, p2} : Finset QGold), p ^ qVal z p :=
              Finset.prod_subset hpf fun p hp hnot => by
                rcases Finset.mem_insert.mp hp with rfl | h2
                · rw [qVal_eq_zero_of_not_mem hzne hp1_prim hp1 hnot, pow_zero]
                · rw [Finset.mem_singleton.mp h2] at hnot ⊢
                  rw [qVal_eq_zero_of_not_mem hzne hp2_prim hp2 hnot, pow_zero]
            rw [h1, Finset.prod_pair hne12]
          have hsum_val : qVal z p1 + qVal z p2 = k := by
            have hgn_eq : qnorm z = q ^ (qVal z p1 + qVal z p2) := by
              rw [qnorm_eq_prod_qPrimeDivisors hzne]
              have h1 : ∏ p ∈ qPrimeDivisors z, qnorm p ^ qVal z p =
                  ∏ p ∈ ({p1, p2} : Finset QGold), qnorm p ^ qVal z p :=
                Finset.prod_subset hpf fun p hp hnot => by
                  rcases Finset.mem_insert.mp hp with rfl | h2
                  · rw [qVal_eq_zero_of_not_mem hzne hp1_prim hp1 hnot, pow_zero]
                  · rw [Finset.mem_singleton.mp h2] at hnot ⊢
                    rw [qVal_eq_zero_of_not_mem hzne hp2_prim hp2 hnot, pow_zero]
              rw [h1, Finset.prod_pair hne12, hgn1, hgn2, ← pow_add]
            exact Nat.pow_right_injective hq.one_lt (hgn_eq.symm.trans hzn)
          refine ⟨qVal z p1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [show k - qVal z p1 = qVal z p2 by omega, ← hprod_eq]
          exact (toPrimary_eq_iff_associated.mpr (associated_prod_qPrimeDivisors z hzne)).trans
            (toPrimary_eq_of_isPrimary hzp)
      rw [qRepCount, hbij, Finset.card_range]
      have hchi_one : ∀ i : ℕ, chi5 ((q ^ i : ℕ) : ZMod 5) = 1 := fun i => by
        rw [Nat.cast_pow, map_pow, chi5_apply_nat]; simp [hsplit]
      simp_rw [hchi_one]
      simp
    · have hqp_prim : IsPrimary (q : QGold) := isPrimary_natCast hq.pos
      have hqp : Prime (q : QGold) := prime_natCast_of_mod_five_two_or_three hq hinert
      have hchi_q : chi5 (q : ZMod 5) = -1 := by
        rw [chi5_apply_nat]
        have hn14 : ¬ (Nat.mod q 5 = 1 ∨ Nat.mod q 5 = 4) := by omega
        simp [hn14, hinert]
      have hsum_alt : ∑ i ∈ Finset.range (k + 1), chi5 ((q ^ i : ℕ) : ZMod 5) =
          if Even k then 1 else 0 := by
        have hrew : ∀ i : ℕ, chi5 ((q ^ i : ℕ) : ZMod 5) = (-1 : ℂ) ^ i := fun i => by
          rw [Nat.cast_pow, map_pow, hchi_q]
        simp_rw [hrew]
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases hm : Even m
          · have hnot : ¬ Even (m + 1) := by rcases hm with ⟨r, rfl⟩; intro ⟨s, hs⟩; omega
            have hpow : (-1 : ℂ) ^ (m + 1) = -1 := by
              rcases hm with ⟨r, rfl⟩; rw [pow_succ, ← two_mul, pow_mul]; norm_num
            simp [hm, hnot, hpow]
          · have hev : Even (m + 1) := by
              rw [Nat.not_even_iff_odd] at hm; rcases hm with ⟨r, rfl⟩; exact ⟨r + 1, by omega⟩
            have hpow : (-1 : ℂ) ^ (m + 1) = 1 := by
              rcases hev with ⟨r, hr⟩; rw [hr, ← two_mul, pow_mul]; norm_num
            simp [hm, hev, hpow]
      rw [hsum_alt]
      by_cases hev : Even k
      · rcases hev with ⟨m, rfl⟩
        have hset : qPrimaryNormSet (q ^ (m + m)) = {toPrimary ((q : QGold) ^ m)} := by
          ext z; simp only [mem_qPrimaryNormSet, Finset.mem_singleton]
          constructor
          · rintro ⟨hzp, hzn⟩
            have hzne := hzp.ne_zero
            have hpf : qPrimeDivisors z ⊆ {(q : QGold)} := by
              intro p hp; rw [Finset.mem_singleton]
              have hp1 := ((mem_qPrimeDivisors hzne).mp hp).1
              have hp2 := ((mem_qPrimeDivisors hzne).mp hp).2.1
              have hdp : qnorm p ∣ q ^ (m + m) := hzn ▸ qnorm_dvd_of_dvd ((mem_qPrimeDivisors hzne).mp hp).2.2
              rcases primaryPrime_dichotomy hp1 hp2 with rfl | ⟨hqp', hq1⟩ | ⟨r, hrp, _, rfl⟩
              · rw [qnorm_pi5] at hdp
                exact absurd ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
                  ((by decide : Nat.Prime 5).dvd_of_dvd_pow hdp)).symm hq5
              · have hqe := (Nat.prime_dvd_prime_iff_eq hqp' hq).mp (hqp'.dvd_of_dvd_pow hdp)
                rw [hqe] at hq1; omega
              · rw [qnorm_natCast] at hdp
                have hrq := (Nat.prime_dvd_prime_iff_eq hrp hq).mp
                  (hrp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by norm_num)) hdp))
                rw [hrq]
            have hgn_val : qnorm z = q ^ (2 * qVal z (q : QGold)) := by
              rw [qnorm_eq_prod_qPrimeDivisors hzne]
              have h1 : ∏ p ∈ qPrimeDivisors z, qnorm p ^ qVal z p =
                  ∏ p ∈ ({(q : QGold)} : Finset QGold), qnorm p ^ qVal z p :=
                Finset.prod_subset hpf fun p hp hnot => by
                  rw [Finset.mem_singleton.mp hp] at hnot ⊢
                  rw [qVal_eq_zero_of_not_mem hzne hqp_prim hqp hnot, pow_zero]
              rw [h1, Finset.prod_singleton, qnorm_natCast, ← pow_mul]
            have hval : qVal z (q : QGold) = m := by
              have he := Nat.pow_right_injective hq.one_lt (hgn_val.symm.trans hzn); omega
            have hprod : ∏ p ∈ qPrimeDivisors z, p ^ qVal z p = (q : QGold) ^ m := by
              have h1 : ∏ p ∈ qPrimeDivisors z, p ^ qVal z p =
                  ∏ p ∈ ({(q : QGold)} : Finset QGold), p ^ qVal z p :=
                Finset.prod_subset hpf fun p hp hnot => by
                  rw [Finset.mem_singleton.mp hp] at hnot ⊢
                  rw [qVal_eq_zero_of_not_mem hzne hqp_prim hqp hnot, pow_zero]
              rw [h1, Finset.prod_singleton, hval]
            have hass := associated_prod_qPrimeDivisors z hzne
            rw [hprod] at hass
            rw [← toPrimary_eq_of_isPrimary hzp, toPrimary_eq_iff_associated]
            exact hass.symm
          · rintro rfl
            refine ⟨toPrimary_isPrimary (pow_ne_zero m hqp.ne_zero), ?_⟩
            rw [qnorm_toPrimary, qnorm_pow, qnorm_natCast, ← pow_mul, two_mul]
        rw [qRepCount, hset, Finset.card_singleton, Nat.cast_one]
        simp [Even.add_self]
      · have hemp : qPrimaryNormSet (q ^ k) = ∅ := by
          ext z; simp only [mem_qPrimaryNormSet, Finset.notMem_empty, iff_false, not_and]
          intro hzp hzn
          have hzne := hzp.ne_zero
          have hpf : qPrimeDivisors z ⊆ {(q : QGold)} := by
            intro p hp; rw [Finset.mem_singleton]
            have hp1 := ((mem_qPrimeDivisors hzne).mp hp).1
            have hp2 := ((mem_qPrimeDivisors hzne).mp hp).2.1
            have hdp : qnorm p ∣ q ^ k := hzn ▸ qnorm_dvd_of_dvd ((mem_qPrimeDivisors hzne).mp hp).2.2
            rcases primaryPrime_dichotomy hp1 hp2 with rfl | ⟨hqp', hq1⟩ | ⟨r, hrp, _, rfl⟩
            · rw [qnorm_pi5] at hdp
              exact absurd ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
                ((by decide : Nat.Prime 5).dvd_of_dvd_pow hdp)).symm hq5
            · have hqe := (Nat.prime_dvd_prime_iff_eq hqp' hq).mp (hqp'.dvd_of_dvd_pow hdp)
              rw [hqe] at hq1; omega
            · rw [qnorm_natCast] at hdp
              have hrq := (Nat.prime_dvd_prime_iff_eq hrp hq).mp
                (hrp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by norm_num)) hdp))
              rw [hrq]
          have hgn_val : qnorm z = q ^ (2 * qVal z (q : QGold)) := by
            rw [qnorm_eq_prod_qPrimeDivisors hzne]
            have h1 : ∏ p ∈ qPrimeDivisors z, qnorm p ^ qVal z p =
                ∏ p ∈ ({(q : QGold)} : Finset QGold), qnorm p ^ qVal z p :=
              Finset.prod_subset hpf fun p hp hnot => by
                rw [Finset.mem_singleton.mp hp] at hnot ⊢
                rw [qVal_eq_zero_of_not_mem hzne hqp_prim hqp hnot, pow_zero]
            rw [h1, Finset.prod_singleton, qnorm_natCast, ← pow_mul]
          have he := Nat.pow_right_injective hq.one_lt (hgn_val.symm.trans hzn)
          exact hev ⟨qVal z (q : QGold), by omega⟩
        rw [qRepCount, hemp, Finset.card_empty, Nat.cast_zero, ite_eq_right hev]

/-- Dedekind representation identity for `ℚ(√5)`: `qRepCount n = (1 * χ₅)(n)`. -/
theorem qRepCount_eq_zetaMul_chi5 (n : ℕ) : (qRepCount n : ℂ) = chi5.zetaMul n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp [qRepCount_zero]
    by_cases hn1 : n = 1
    · subst hn1; rw [qRepCount_one, Nat.cast_one, chi5.isMultiplicative_zetaMul.map_one]
    let p := n.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    let k := n.factorization p
    have hpk : p ^ k ∣ n := Nat.ordProj_dvd n p
    let m := n / p ^ k
    have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk
    have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hn0).pow_left k
    have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp hn0 (Nat.minFac_dvd n)
    have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
    have hm_lt : m < n := Nat.div_lt_self (by omega) hpk_gt1
    rw [← hmul, qRepCount_mul_of_coprime hcop, Nat.cast_mul,
      chi5.isMultiplicative_zetaMul.map_mul_of_coprime hcop,
      qRepCount_prime_pow hp k, ih m hm_lt]

/-- Dedekind zeta function of `ℚ(√5)`, defined as `ζ(s) L(s, χ₅)`. -/
def qZeta (s : ℂ) : ℂ := riemannZeta s * chi5.LFunction s

lemma LSeriesSummable_qRepCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (qRepCount n : ℂ)) s :=
  (LSeriesSummable_congr s (fun {n} _ => qRepCount_eq_zetaMul_chi5 n)).mpr (chi5.LSeriesSummable_zetaMul hs)

lemma LSeries_qRepCount_eq_qZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (qRepCount n : ℂ)) s = qZeta s := by
  rw [LSeries_congr (fun {n} _ => qRepCount_eq_zetaMul_chi5 n) s]
  exact OAI.LargePrimeGaps.LSeries_zetaMul_eq chi5 hs

lemma qZeta_differentiableAt {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ qZeta s :=
  (differentiableAt_riemannZeta hs).mul
    ((DirichletCharacter.differentiable_LFunction chi5_ne_one).differentiableAt)

lemma chi5_LFunction_one_pos : 0 < (chi5.LFunction 1).re ∧ (chi5.LFunction 1).im = 0 :=
  ⟨OAI.LargePrimeGaps.quadratic_LFunction_re_pos_one chi5_ne_one chi5_sq,
    OAI.LargePrimeGaps.quadratic_LFunction_im chi5_ne_one chi5_sq (x := 1) zero_lt_one⟩

/-- Real negativity of `qZeta` just to the left of `s = 1`. -/
lemma qZeta_re_neg_near_one :
    ∃ β₀ : ℝ, 99 / 100 ≤ β₀ ∧ β₀ < 1 ∧
      ∀ β : ℝ, β₀ ≤ β → β < 1 → (qZeta (β : ℂ)).im = 0 ∧ (qZeta (β : ℂ)).re < 0 := by
  have hc : Continuous (fun x : ℝ => (chi5.LFunction (x : ℂ)).re) :=
    Complex.continuous_re.comp
      ((DirichletCharacter.differentiable_LFunction chi5_ne_one).continuous.comp Complex.continuous_ofReal)
  have hev : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), 0 < (chi5.LFunction (x : ℂ)).re :=
    (hc.continuousAt.tendsto).eventually (lt_mem_nhds chi5_LFunction_one_pos.1)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let β₀ := max (99 / 100 : ℝ) (1 - δ / 2)
  refine ⟨β₀, le_max_left _ _, max_lt (by norm_num) (by linarith only [hδ]), fun β hβ0 hβ1 => ?_⟩
  have hβ99 : 99 / 100 ≤ β := le_trans (le_max_left _ _) hβ0
  have hβpos : 0 < β := by linarith only [hβ99]
  have hdist : dist β 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith only [hβ1])]
    linarith only [le_trans (le_max_right _ _) hβ0, hδ]
  have hchi_re : 0 < (chi5.LFunction (β : ℂ)).re := hball hdist
  have hchi_im : (chi5.LFunction (β : ℂ)).im = 0 :=
    OAI.LargePrimeGaps.quadratic_LFunction_im chi5_ne_one chi5_sq hβpos
  have hz_re : (riemannZeta (β : ℂ)).re < 0 :=
    OAI.LargePrimeGaps.zeta_re_neg_near_one hβ99 hβ1
  have hz_im : (riemannZeta (β : ℂ)).im = 0 := by
    have hreg := OAI.LargePrimeGaps.zetaRegular_eq (s := (β : ℂ)) (by simpa using hβpos)
      (by intro h; have := congrArg Complex.re h; simp at this; linarith only [this, hβ1])
    have him_reg : (OAI.LargePrimeGaps.zetaRegular (β : ℂ)).im = 0 := by
      unfold OAI.LargePrimeGaps.zetaRegular
      apply OAI.LargePrimeGaps.regularSeries_im_zero
      · intro n; unfold OAI.LargePrimeGaps.positiveCoefficients; split_ifs <;> simp
      · simp
      · exact zero_le_one
      · intro t ht; exact OAI.LargePrimeGaps.discrepancy_constant_bound ht.le
      · exact hβpos
    have hpole_im : ((1 : ℂ) / ((β : ℂ) - 1)).im = 0 := by
      have : (1 : ℂ) / ((β : ℂ) - 1) = (((1 : ℝ) / (β - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    have hsub := congrArg Complex.im hreg
    simp only [Complex.sub_im, him_reg, hpole_im, sub_zero] at hsub
    exact hsub.symm
  exact ⟨by simp [qZeta, Complex.mul_im, hz_im, hchi_im],
    by simp only [qZeta, Complex.mul_re, hz_im, hchi_im, mul_zero, sub_zero]
       exact mul_neg_of_neg_of_pos hz_re hchi_re⟩

/-! ### Section 4: Prime Ideal Theorem for `QGold` directly from `OAI.LargePrimeGaps.siegelWalfisz` -/

/-- Exact norm-fiber identity: `∑ z ∈ qPrimaryNormSet n, qLambda z = Λ(n) * (1 + χ₅(n))`. -/
lemma sum_qPrimaryNormSet_qLambda_eq (n : ℕ) :
    (∑ z ∈ qPrimaryNormSet n, (qLambda z : ℂ)) =
      (1 + chi5 (n : ZMod 5)) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [qPrimaryNormSet_zero]
  by_cases hn1 : n = 1
  · subst hn1
    rw [qPrimaryNormSet_one, Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one,
      Complex.ofReal_zero, mul_zero]
    have hlam1 : qLambda 1 = 0 := by
      unfold qLambda
      rw [dite_eq_right]
      rintro ⟨p, k, _, hp, hk, hass⟩
      have h1 : qnorm p ^ k = 1 := by rw [← qnorm_pow, qnorm_eq_of_associated hass, qnorm_one]
      have h4 := four_le_qnorm_of_prime hp
      have : 4 ≤ qnorm p ^ k := le_trans h4 (Nat.le_self_pow (by omega) _)
      omega
    simp [hlam1]
  by_cases hpp : IsPrimePow n
  · rcases hpp with ⟨q, k, hq_ir, hk_pos, rfl⟩
    have hq : Nat.Prime q := Nat.prime_iff.mpr hq_ir
    have hlam_nat : ArithmeticFunction.vonMangoldt (q ^ k) = Real.log (q : ℝ) :=
      ArithmeticFunction.vonMangoldt_apply_pow hk_pos.ne' |> fun h => h.trans (ArithmeticFunction.vonMangoldt_apply_prime hq)
    rw [hlam_nat]
    -- Every z ∈ qPrimaryNormSet (q^k) with qLambda z ≠ 0 is a primary prime power of norm q^k
    by_cases hq5 : q = 5
    · subst hq5
      have hset : qPrimaryNormSet (5 ^ k) = {toPrimary (pi5 ^ k)} := by
        ext z; simp only [mem_qPrimaryNormSet, Finset.mem_singleton]
        constructor
        · rintro ⟨hzp, hzn⟩
          have hzne := hzp.ne_zero
          have hpf : qPrimeDivisors z ⊆ {pi5} := by
            intro p hp; rw [Finset.mem_singleton]
            have hp1 := ((mem_qPrimeDivisors hzne).mp hp).1
            have hp2 := ((mem_qPrimeDivisors hzne).mp hp).2.1
            have hdp : qnorm p ∣ 5 ^ k := hzn ▸ qnorm_dvd_of_dvd ((mem_qPrimeDivisors hzne).mp hp).2.2
            rcases primaryPrime_dichotomy hp1 hp2 with h1 | ⟨hqp, hq1⟩ | ⟨r, hrp, hr2, rfl⟩
            · exact h1
            · have h5e := (Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 5)).mp (hqp.dvd_of_dvd_pow hdp)
              rw [h5e] at hq1; rcases hq1 with h | h <;> exact absurd h (by decide)
            · rw [qnorm_natCast] at hdp
              have hre := (Nat.prime_dvd_prime_iff_eq hrp (by decide : Nat.Prime 5)).mp
                (hrp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by norm_num)) hdp))
              rw [hre] at hr2; rcases hr2 with h | h <;> exact absurd h (by decide)
          have hgn_val : qnorm z = 5 ^ qVal z pi5 := by
            rw [qnorm_eq_prod_qPrimeDivisors hzne]
            have h1 : ∏ p ∈ qPrimeDivisors z, qnorm p ^ qVal z p =
                ∏ p ∈ ({pi5} : Finset QGold), qnorm p ^ qVal z p :=
              Finset.prod_subset hpf fun p hp hnot => by
                rw [Finset.mem_singleton.mp hp] at hnot ⊢
                rw [qVal_eq_zero_of_not_mem hzne isPrimary_pi5 prime_pi5 hnot, pow_zero]
            rw [h1, Finset.prod_singleton, qnorm_pi5]
          have hk : qVal z pi5 = k := Nat.pow_right_injective (by norm_num : 1 < 5) (hgn_val.symm.trans hzn)
          have hprod : ∏ p ∈ qPrimeDivisors z, p ^ qVal z p = pi5 ^ k := by
            have h1 : ∏ p ∈ qPrimeDivisors z, p ^ qVal z p =
                ∏ p ∈ ({pi5} : Finset QGold), p ^ qVal z p :=
              Finset.prod_subset hpf fun p hp hnot => by
                rw [Finset.mem_singleton.mp hp] at hnot ⊢
                rw [qVal_eq_zero_of_not_mem hzne isPrimary_pi5 prime_pi5 hnot, pow_zero]
            rw [h1, Finset.prod_singleton, hk]
          have hass := associated_prod_qPrimeDivisors z hzne
          rw [hprod] at hass
          rw [← toPrimary_eq_of_isPrimary hzp, toPrimary_eq_iff_associated]
          exact hass.symm
        · rintro rfl
          exact ⟨toPrimary_isPrimary (pow_ne_zero k prime_pi5.ne_zero), by rw [qnorm_toPrimary, qnorm_pow, qnorm_pi5]⟩
      rw [hset, Finset.sum_singleton, qLambda_of_associated (toPrimary_associated _),
        qLambda_prime_pow prime_pi5 hk_pos, qnorm_pi5]
      have hchi0 : chi5 ((5 ^ k : ℕ) : ZMod 5) = 0 := by
        rw [chi5_apply_nat]
        have : Nat.mod (5 ^ k) 5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 hk_pos.ne')
        simp [this]
      rw [hchi0]; ring
    · have hmod_cases : (Nat.mod q 5 = 1 ∨ Nat.mod q 5 = 4) ∨ (Nat.mod q 5 = 2 ∨ Nat.mod q 5 = 3) := by
        have hlt : q % 5 < 5 := Nat.mod_lt q (by decide : 0 < 5)
        have hne0 : q % 5 ≠ 0 := fun h0 =>
          hq5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        change (q % 5 = 1 ∨ q % 5 = 4) ∨ (q % 5 = 2 ∨ q % 5 = 3)
        omega
      rcases hmod_cases with hsplit | hinert
      · obtain ⟨p1, p2, hne12, hp1_prim, hp1, hgn1, hp2_prim, hp2, hgn2, _, huniq⟩ :=
          exists_two_primary_primes_of_split hq hsplit
        have hchi1 : chi5 ((q ^ k : ℕ) : ZMod 5) = 1 := by
          rw [Nat.cast_pow, map_pow, chi5_apply_nat]; simp [hsplit]
        rw [hchi1]
        -- Only z = toPrimary (p1 ^ k) and z = toPrimary (p2 ^ k) have qLambda z ≠ 0 in qPrimaryNormSet (q^k)
        set z1 := toPrimary (p1 ^ k)
        set z2 := toPrimary (p2 ^ k)
        have hz1_mem : z1 ∈ qPrimaryNormSet (q ^ k) :=
          mem_qPrimaryNormSet.mpr ⟨toPrimary_isPrimary (pow_ne_zero _ hp1.ne_zero),
            by rw [qnorm_toPrimary, qnorm_pow, hgn1]⟩
        have hz2_mem : z2 ∈ qPrimaryNormSet (q ^ k) :=
          mem_qPrimaryNormSet.mpr ⟨toPrimary_isPrimary (pow_ne_zero _ hp2.ne_zero),
            by rw [qnorm_toPrimary, qnorm_pow, hgn2]⟩
        have hz12_ne : z1 ≠ z2 := by
          intro h
          have hv1 : qVal z1 p1 = k := by
            rw [qVal_toPrimary (pow_ne_zero _ hp1.ne_zero) hp1, qVal_pow hp1.ne_zero hp1,
              qVal_self_of_prime hp1, mul_one]
          have hv2 : qVal z2 p1 = 0 := by
            rw [qVal_toPrimary (pow_ne_zero _ hp2.ne_zero) hp1, qVal_pow hp2.ne_zero hp1,
              qVal_prime_of_ne hp2_prim hp2 hp1_prim hp1 hne12.symm, mul_zero]
          rw [h] at hv1; omega
        have hsupp : ∀ z ∈ qPrimaryNormSet (q ^ k), z ∉ ({z1, z2} : Finset QGold) → (qLambda z : ℂ) = 0 := by
          intro z hz hnot
          suffices qLambda z = 0 by simp [this]
          by_contra hne0
          have hex : ∃ (p : QGold) (j : ℕ), IsPrimary p ∧ Prime p ∧ 1 ≤ j ∧ Associated (p ^ j) z := by
            by_contra hno; unfold qLambda at hne0; rw [dite_eq_right hno] at hne0; exact hne0 rfl
          rcases hex with ⟨p, j, hp_1, hp_2, hj1, hass⟩
          have hgnz := (mem_qPrimaryNormSet.mp hz).2
          have hpn_pow : qnorm p ^ j = q ^ k := by rw [← qnorm_pow, qnorm_eq_of_associated hass, hgnz]
          have hdp : qnorm p ∣ q ^ k := ⟨qnorm p ^ (j - 1), by
            rw [← pow_succ', show j - 1 + 1 = j by omega]; exact hpn_pow.symm⟩
          have hgnp : qnorm p = q := by
            rcases primaryPrime_dichotomy hp_1 hp_2 with rfl | ⟨hqp', _⟩ | ⟨r, hrp, hr2, rfl⟩
            · rw [qnorm_pi5] at hdp
              exact absurd ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
                ((by decide : Nat.Prime 5).dvd_of_dvd_pow hdp)).symm hq5
            · exact (Nat.prime_dvd_prime_iff_eq hqp' hq).mp (hqp'.dvd_of_dvd_pow hdp)
            · rw [qnorm_natCast] at hdp
              have hrq := (Nat.prime_dvd_prime_iff_eq hrp hq).mp
                (hrp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by norm_num)) hdp))
              rw [hrq] at hr2; omega
          rw [hgnp] at hpn_pow
          have hjk : j = k := Nat.pow_right_injective hq.one_lt hpn_pow
          subst hjk
          have hz_eq : z = toPrimary (p ^ j) := by
            rw [← toPrimary_eq_of_isPrimary (mem_qPrimaryNormSet.mp hz).1, toPrimary_eq_iff_associated]
            exact hass.symm
          rcases huniq p hp_1 hp_2 hgnp with rfl | rfl
          · exact hnot (by simp [hz_eq, z1])
          · exact hnot (by simp [hz_eq, z2])
        rw [← Finset.sum_subset (show ({z1, z2} : Finset QGold) ⊆ qPrimaryNormSet (q ^ k) by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
            · exact hz1_mem
            · rw [Finset.mem_singleton.mp h2]; exact hz2_mem) hsupp,
          Finset.sum_pair hz12_ne]
        dsimp [z1, z2]
        rw [qLambda_of_associated (toPrimary_associated _), qLambda_prime_pow hp1 hk_pos, hgn1,
          qLambda_of_associated (toPrimary_associated _), qLambda_prime_pow hp2 hk_pos, hgn2]
        ring
      · -- Inert prime q ≡ 2, 3 (mod 5)
        have hqp_prim : IsPrimary (q : QGold) := isPrimary_natCast hq.pos
        have hqp : Prime (q : QGold) := prime_natCast_of_mod_five_two_or_three hq hinert
        have hchi_q : chi5 (q : ZMod 5) = -1 := by
          rw [chi5_apply_nat]
          have hn14 : ¬ (Nat.mod q 5 = 1 ∨ Nat.mod q 5 = 4) := by omega
          simp [hn14, hinert]
        have hchi_pow : chi5 ((q ^ k : ℕ) : ZMod 5) = (-1 : ℂ) ^ k := by
          rw [Nat.cast_pow, map_pow, hchi_q]
        rw [hchi_pow]
        by_cases hev : Even k
        · rcases hev with ⟨m, rfl⟩
          have hm_pos : 1 ≤ m := by omega
          have hpow1 : (-1 : ℂ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
          rw [hpow1]
          have hset : qPrimaryNormSet (q ^ (m + m)) = {toPrimary ((q : QGold) ^ m)} := by
            have hcard : qRepCount (q ^ (m + m)) = 1 := by
              have h := qRepCount_prime_pow hq (m + m)
              rw [chi5_zetaMul_prime_pow hq (m + m)] at h
              have hrew : ∀ i : ℕ, chi5 ((q ^ i : ℕ) : ZMod 5) = (-1 : ℂ) ^ i := fun i => by
                rw [Nat.cast_pow, map_pow, hchi_q]
              simp_rw [hrew] at h
              have hsum1 : ∑ i ∈ Finset.range (m + m + 1), (-1 : ℂ) ^ i = 1 := by
                have h2 : ∀ r : ℕ, ∑ i ∈ Finset.range (r + r + 1), (-1 : ℂ) ^ i = 1 := by
                  intro r; induction r with
                  | zero => simp
                  | succ r ih =>
                    rw [show r + 1 + (r + 1) + 1 = (r + r + 1) + 1 + 1 by omega,
                      Finset.sum_range_succ, Finset.sum_range_succ, ih]
                    have hp1 : (-1 : ℂ) ^ (r + r + 1) = -1 := by
                      rw [pow_succ, ← two_mul, pow_mul]; norm_num
                    have hp2 : (-1 : ℂ) ^ (r + r + 1 + 1) = 1 := by
                      rw [show r + r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
                    rw [hp1, hp2]; ring
                exact h2 m
              rw [hsum1] at h; exact_mod_cast h
            have hmem : toPrimary ((q : QGold) ^ m) ∈ qPrimaryNormSet (q ^ (m + m)) :=
              mem_qPrimaryNormSet.mpr ⟨toPrimary_isPrimary (pow_ne_zero m hqp.ne_zero),
                by rw [qnorm_toPrimary, qnorm_pow, qnorm_natCast, ← pow_mul, two_mul]⟩
            exact (Finset.card_eq_one.mp hcard).elim fun w hw => by
              have : toPrimary ((q : QGold) ^ m) = w := Finset.mem_singleton.mp (hw ▸ hmem)
              rw [this, hw]
          rw [hset, Finset.sum_singleton, qLambda_of_associated (toPrimary_associated _),
            qLambda_prime_pow hqp hm_pos, qnorm_natCast, Nat.cast_pow, Real.log_pow]
          push_cast; ring
        · have hodd := Nat.not_even_iff_odd.mp hev
          have hpow1 : (-1 : ℂ) ^ k = -1 := by
            rcases hodd with ⟨m, rfl⟩; rw [pow_succ, pow_mul]; norm_num
          rw [hpow1]
          have hcard0 : qRepCount (q ^ k) = 0 := by
            have h := qRepCount_prime_pow hq k
            rw [chi5_zetaMul_prime_pow hq k] at h
            have hrew : ∀ i : ℕ, chi5 ((q ^ i : ℕ) : ZMod 5) = (-1 : ℂ) ^ i := fun i => by
              rw [Nat.cast_pow, map_pow, hchi_q]
            simp_rw [hrew] at h
            have hsum0 : ∑ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ i = 0 := by
              have h2 : ∀ r : ℕ, ∑ i ∈ Finset.range (2 * r + 1 + 1), (-1 : ℂ) ^ i = 0 := by
                intro r; induction r with
                | zero => simp [Finset.sum_range_succ]
                | succ r ih =>
                  rw [show 2 * (r + 1) + 1 + 1 = (2 * r + 1 + 1) + 1 + 1 by omega,
                    Finset.sum_range_succ, Finset.sum_range_succ, ih]
                  have hp1 : (-1 : ℂ) ^ (2 * r + 1 + 1) = 1 := by
                    rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
                  have hp2 : (-1 : ℂ) ^ (2 * r + 1 + 1 + 1) = -1 := by
                    rw [pow_succ, hp1]; ring
                  rw [hp1, hp2]; ring
              rcases hodd with ⟨m, rfl⟩
              exact h2 m
            rw [hsum0] at h; exact_mod_cast h
          have hemp : qPrimaryNormSet (q ^ k) = ∅ := Finset.card_eq_zero.mp hcard0
          rw [hemp, Finset.sum_empty]; ring
  · -- n is NOT a prime power: both sides are 0!
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, Complex.ofReal_zero, mul_zero]
    refine Finset.sum_eq_zero fun z hz => ?_
    suffices qLambda z = 0 by simp [this]
    by_contra hne0
    have hex : ∃ (p : QGold) (j : ℕ), IsPrimary p ∧ Prime p ∧ 1 ≤ j ∧ Associated (p ^ j) z := by
      by_contra hno; unfold qLambda at hne0; rw [dite_eq_right hno] at hne0; exact hne0 rfl
    rcases hex with ⟨p, j, hp1, hp2, hj1, hass⟩
    have hgn : qnorm p ^ j = n := by rw [← qnorm_pow, qnorm_eq_of_associated hass, (mem_qPrimaryNormSet.mp hz).2]
    apply hpp
    rw [← hgn]
    rcases primaryPrime_dichotomy hp1 hp2 with rfl | ⟨hqp, _⟩ | ⟨q, hq, _, rfl⟩
    · rw [qnorm_pi5]; exact (Nat.prime_iff.mp (by decide : Nat.Prime 5)).isPrimePow.pow (by omega)
    · exact (Nat.prime_iff.mp hqp).isPrimePow.pow (by omega)
    · rw [qnorm_natCast, ← pow_mul]; exact (Nat.prime_iff.mp hq).isPrimePow.pow (by omega)

/-- **Prime Ideal Theorem for `QGold`**: `|(∑ x ∈ qPrimaryBall X, qLambda x) - X| ≤ C * X / (log X)^B`,
proved directly from `OAI.LargePrimeGaps.siegelWalfisz` applied to `1` and `chi5`. -/
theorem qgold_prime_ideal_theorem (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |(∑ x ∈ qPrimaryBall X, qLambda x) - (X : ℝ)| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ := OAI.LargePrimeGaps.siegelWalfisz B 1 hB zero_lt_one
  set X₀ : ℕ := max (⌈x₀⌉₊ + 1) (⌈Real.exp 5⌉₊ + 1)
  -- For X < X₀, bound directly using finite maximum
  have hsum_id : ∀ X : ℕ, ((∑ x ∈ qPrimaryBall X, qLambda x : ℝ) : ℂ) =
      OAI.LargePrimeGaps.primeCharacterPrefix (X : ℝ) (1 : DirichletCharacter ℂ 1) +
      OAI.LargePrimeGaps.primeCharacterPrefix (X : ℝ) chi5 := by
    intro X
    rw [Complex.ofReal_sum, sum_qPrimaryBall_eq_sum_norm]
    simp_rw [sum_qPrimaryNormSet_qLambda_eq]
    unfold OAI.LargePrimeGaps.primeCharacterPrefix
    rw [Nat.floor_natCast, ← Finset.sum_add_distrib]
    have hIcc : Finset.Icc 1 X = Finset.Ioc 0 X := by ext n; simp; omega
    rw [hIcc]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      have : (n : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [this, map_one]
    rw [h1]; ring
  -- Choose C large enough to cover both X ≥ X₀ and 2 ≤ X < X₀
  let Csmall : ℝ := (60 * (X₀ : ℝ) * (Real.log (X₀ : ℝ) + 1) + (X₀ : ℝ)) * (Real.log (X₀ : ℝ) + 1) ^ B
  let C : ℝ := max (2 * M) (Csmall + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2 * M) (le_max_left _ _)
  refine ⟨C, hC_pos, fun X hX2 => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hbig : X₀ ≤ X
  · have hx0_le : x₀ ≤ (X : ℝ) := by
      have h1 : x₀ ≤ (⌈x₀⌉₊ : ℝ) := Nat.le_ceil x₀
      have h2 : (⌈x₀⌉₊ + 1 : ℕ) ≤ X := le_trans (le_max_left _ _) hbig
      have h2r : ((⌈x₀⌉₊ + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2
      push_cast at h2r; linarith
    have hlog5 : 5 ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp 5 ≤ (⌈Real.exp 5⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp 5⌉₊ + 1 : ℕ) ≤ X := le_trans (le_max_right _ _) hbig
      have h2r : ((⌈Real.exp 5⌉₊ + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2
      push_cast at h2r
      have h3 := Real.log_le_log (Real.exp_pos 5) (by linarith : Real.exp 5 ≤ (X : ℝ))
      rwa [Real.log_exp] at h3
    have h1_prim : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
      unfold DirichletCharacter.IsPrimitive
      exact Nat.dvd_one.mp (DirichletCharacter.conductor_dvd_level _)
    have hsw1 := hSW (X : ℝ) hx0_le 1 zero_lt_one (by rw [Real.rpow_one]; norm_num; linarith) 1 h1_prim
    have hsw5 := hSW (X : ℝ) hx0_le 5 (by decide) (by rw [Real.rpow_one]; norm_num; linarith) chi5 chi5_isPrimitive
    unfold OAI.LargePrimeGaps.primeCharacterError at hsw1 hsw5
    rw [ite_eq_left rfl, Complex.ofReal_natCast] at hsw1
    rw [ite_eq_right chi5_ne_one, sub_zero] at hsw5
    have hdiffC : (((∑ x ∈ qPrimaryBall X, qLambda x) - (X : ℝ) : ℝ) : ℂ) =
        (OAI.LargePrimeGaps.primeCharacterPrefix (X : ℝ) (1 : DirichletCharacter ℂ 1) - (X : ℂ)) +
        OAI.LargePrimeGaps.primeCharacterPrefix (X : ℝ) chi5 := by
      rw [Complex.ofReal_sub, Complex.ofReal_natCast, hsum_id X]; ring
    have hnorm : |(∑ x ∈ qPrimaryBall X, qLambda x) - (X : ℝ)| ≤
        2 * M * (X : ℝ) * (Real.log (X : ℝ)) ^ (-B) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiffC]
      exact (norm_add_le _ _).trans (by linarith only [hsw1, hsw5])
    rw [Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv] at hnorm
    have h2M_le : 2 * M ≤ C := le_max_left _ _
    have hfrac_nn : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ B := by positivity
    calc |(∑ x ∈ qPrimaryBall X, qLambda x) - (X : ℝ)|
        ≤ 2 * M * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by linarith
      _ = (2 * M) * ((X : ℝ) / (Real.log (X : ℝ)) ^ B) := by ring
      _ ≤ C * ((X : ℝ) / (Real.log (X : ℝ)) ^ B) := mul_le_mul_of_nonneg_right h2M_le hfrac_nn
      _ = C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring
  · push Not at hbig
    have hX_le : (X : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hbig.le
    have hsum_le : ∑ x ∈ qPrimaryBall X, qLambda x ≤ 60 * (X : ℝ) * Real.log (X : ℝ) := by
      calc ∑ x ∈ qPrimaryBall X, qLambda x
          ≤ ∑ _x ∈ qPrimaryBall X, Real.log (X : ℝ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hp := (mem_qPrimaryBall.mp hx).1
            have hle := (mem_qPrimaryBall.mp hx).2
            exact (qLambda_le_log_qnorm hp.ne_zero).trans
              (Real.log_le_log (by exact_mod_cast (qnorm_pos_iff x).mpr hp.ne_zero) (by exact_mod_cast hle))
        _ = ((qPrimaryBall X).card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (60 * (X : ℝ)) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right (card_qPrimaryBall_le_linear (by omega)) hlogX_pos.le
        _ = 60 * (X : ℝ) * Real.log (X : ℝ) := by ring
    have hsum_nn : 0 ≤ ∑ x ∈ qPrimaryBall X, qLambda x :=
      Finset.sum_nonneg fun x _ => qLambda_nonneg x
    have habs : |(∑ x ∈ qPrimaryBall X, qLambda x) - (X : ℝ)| ≤
        60 * (X : ℝ) * Real.log (X : ℝ) + (X : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (X₀ : ℝ) + 1 := by
      have := Real.log_le_log hXpos hX_le; linarith
    have hpow_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (X₀ : ℝ) + 1) ^ B :=
      Real.rpow_le_rpow hlogX_pos.le hlog_le hB.le
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    have hlogX0_nn : 0 ≤ Real.log (X₀ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ X₀ by omega))
    have hCsmall_le : Csmall ≤ C := le_trans (by linarith) (le_max_right _ _)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos B)]
    calc |(∑ x ∈ qPrimaryBall X, qLambda x) - (X : ℝ)| * (Real.log (X : ℝ)) ^ B
        ≤ (60 * (X : ℝ) * Real.log (X : ℝ) + (X : ℝ)) * (Real.log (X₀ : ℝ) + 1) ^ B :=
          mul_le_mul habs hpow_le (Real.rpow_nonneg hlogX_pos.le B) (by positivity)
      _ ≤ (60 * (X₀ : ℝ) * (Real.log (X₀ : ℝ) + 1) + (X₀ : ℝ)) * (Real.log (X₀ : ℝ) + 1) ^ B := by
          have h1 : 60 * (X : ℝ) * Real.log (X : ℝ) + (X : ℝ) ≤
              60 * (X₀ : ℝ) * (Real.log (X₀ : ℝ) + 1) + (X₀ : ℝ) := by
            have : 60 * (X : ℝ) * Real.log (X : ℝ) ≤ 60 * (X₀ : ℝ) * (Real.log (X₀ : ℝ) + 1) :=
              mul_le_mul (by linarith) hlog_le hlogX_pos.le (by positivity)
            linarith
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Csmall := rfl
      _ ≤ C * (X : ℝ) := by
          have : Csmall ≤ C := hCsmall_le
          nlinarith [hC_pos, hX_ge1]

end

end QGold5Mitsui
