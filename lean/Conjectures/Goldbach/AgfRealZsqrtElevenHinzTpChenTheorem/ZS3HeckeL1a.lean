import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.ZS3Arithmetic

-- Adapted from AntZsqrt3RademacherMitsuiTernary/ZS3HeckeL1a.lean (jiazhenz026, b14ada532, Apache-2.0).
-- Uses the present arithmetic or the corresponding analytic lemmas.
/- Adapted from ZS3HeckeL1a for discriminant 44. -/
namespace ZS3Mitsui

open scoped BigOperators Classical

noncomputable section

/-! ### Section 1: Valuations `qVal`, factorization, and Möbius / von Mangoldt identities -/

/-- Prime valuation of `z` at a prime `p` in `ZS3` (`0` if `z = 0` or `¬ Prime p`). -/
def qVal (z p : ZS3) : ℕ :=
  if z ≠ 0 ∧ Prime p then
    ((Finset.range (qnorm z + 1)).filter (fun k => p ^ k ∣ z)).max' ⟨0, by simp⟩
  else 0

lemma qnorm_le_of_dvd {a b : ZS3} (hb : b ≠ 0) (h : a ∣ b) : qnorm a ≤ qnorm b :=
  Nat.le_of_dvd ((qnorm_pos_iff b).mpr hb) (qnorm_dvd_of_dvd h)

lemma pow_qVal_dvd {z p : ZS3} (hz : z ≠ 0) (hp : Prime p) : p ^ qVal z p ∣ z := by
  have hcond : z ≠ 0 ∧ Prime p := ⟨hz, hp⟩
  have hq : qVal z p = ((Finset.range (qnorm z + 1)).filter (fun k => p ^ k ∣ z)).max' ⟨0, by simp⟩ := by
    simp [qVal, hcond]
  rw [hq]
  have hmem := Finset.max'_mem ((Finset.range (qnorm z + 1)).filter (fun k => p ^ k ∣ z)) ⟨0, by simp⟩
  exact (Finset.mem_filter.mp hmem).2

lemma pow_dvd_iff_le_qVal {z p : ZS3} (hz : z ≠ 0) (hp : Prime p) (k : ℕ) :
    p ^ k ∣ z ↔ k ≤ qVal z p := by
  constructor
  · intro hd
    have hgn : qnorm p ^ k ≤ qnorm z := by rw [← qnorm_pow]; exact qnorm_le_of_dvd hz hd
    have hk_lt : k < qnorm z + 1 := by
      have h4 : 2 ≤ qnorm p := two_le_qnorm_of_prime hp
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

lemma qVal_pos_iff {z p : ZS3} (hz : z ≠ 0) (hp : Prime p) : 0 < qVal z p ↔ p ∣ z := by
  have h := pow_dvd_iff_le_qVal hz hp 1
  simp only [pow_one] at h; rw [h]; omega

lemma qVal_mul {x y p : ZS3} (hx : x ≠ 0) (hy : y ≠ 0) (hp : Prime p) :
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

lemma qVal_pow {z p : ZS3} (hz : z ≠ 0) (hp : Prime p) (k : ℕ) :
    qVal (z ^ k) p = k * qVal z p := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    by_contra hne
    have : p ∣ 1 := (qVal_pos_iff one_ne_zero hp).mp (Nat.pos_of_ne_zero hne)
    exact hp.not_isUnit (isUnit_of_dvd_one this)
  | succ k ih =>
    rw [pow_succ, qVal_mul (pow_ne_zero k hz) hz hp, ih, Nat.succ_mul]

lemma qVal_of_associated {x y p : ZS3} (hx : x ≠ 0) (hp : Prime p) (h : Associated x y) :
    qVal x p = qVal y p := by
  have hy : y ≠ 0 := fun h0 => hx (by rcases h.symm with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact hu.symm)
  apply le_antisymm
  · rw [← pow_dvd_iff_le_qVal hy hp, ← h.dvd_iff_dvd_right]; exact pow_qVal_dvd hx hp
  · rw [← pow_dvd_iff_le_qVal hx hp, h.dvd_iff_dvd_right]; exact pow_qVal_dvd hy hp

lemma qVal_toRep {z p : ZS3} (hz : z ≠ 0) (hp : Prime p) :
    qVal (toRep z) p = qVal z p :=
  qVal_of_associated (toRep_isRep hz).ne_zero hp (toRep_associated z)

lemma qVal_self_of_prime {p : ZS3} (hp : Prime p) : qVal p p = 1 := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have hd : p ^ 2 ∣ p := (pow_dvd_iff_le_qVal hp.ne_zero hp 2).mpr hgt
    have hgn : qnorm p ^ 2 ≤ qnorm p := by rw [← qnorm_pow]; exact qnorm_le_of_dvd hp.ne_zero hd
    have h4 := two_le_qnorm_of_prime hp
    nlinarith
  · exact (pow_dvd_iff_le_qVal hp.ne_zero hp 1).mp (by simp)

lemma qVal_eq_zero_of_not_mem {z p : ZS3} (hz : z ≠ 0) (hpp : IsRep p) (hp : Prime p)
    (hnot : p ∉ qPrimeDivisors z) : qVal z p = 0 := by
  by_contra hne
  have hd : p ∣ z := (qVal_pos_iff hz hp).mp (Nat.pos_of_ne_zero hne)
  exact hnot ((mem_qPrimeDivisors hz).mpr ⟨hpp, hp, hd⟩)

lemma qVal_prime_of_ne {p q : ZS3} (hp1 : IsRep p) (hp2 : Prime p)
    (hq1 : IsRep q) (hq2 : Prime q) (hne : p ≠ q) : qVal p q = 0 := by
  by_contra h0
  have hd : q ∣ p := (qVal_pos_iff hp2.ne_zero hq2).mp (Nat.pos_of_ne_zero h0)
  have hass := associated_of_prime_dvd_prime hq2 hp2 hd
  apply hne
  rw [← toRep_eq_of_isRep hp1, ← toRep_eq_of_isRep hq1, toRep_eq_iff_associated]
  exact hass.symm

lemma qVal_prod {ι : Type*} {s : Finset ι} {f : ι → ZS3} {p : ZS3}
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

lemma qnorm_prod {ι : Type*} (s : Finset ι) (f : ι → ZS3) :
    qnorm (∏ i ∈ s, f i) = ∏ i ∈ s, qnorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, qnorm_mul, ih]

/-- Every nonzero element `z` is associated to `∏ p ∈ qPrimeDivisors z, p ^ qVal z p`. -/
lemma associated_prod_qPrimeDivisors (z : ZS3) (hz : z ≠ 0) :
    Associated (∏ p ∈ qPrimeDivisors z, p ^ qVal z p) z := by
  suffices h : ∀ N : ℕ, ∀ w : ZS3, w ≠ 0 → qnorm w ≤ N →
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
      set p : ZS3 := toRep p0
      have hp_prim : IsRep p := toRep_isRep hp0.ne_zero
      have hp : Prime p := (toRep_associated p0).prime_iff.mpr hp0
      have hpw : p ∣ w := (toRep_associated p0).dvd_iff_dvd_left.mpr hp0_dvd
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
        have h4 : 2 ≤ qnorm p := two_le_qnorm_of_prime hp
        have h4k : 2 ≤ qnorm p ^ kw :=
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
            rw [← toRep_eq_of_isRep hq1, ← toRep_eq_of_isRep hp_prim,
              toRep_eq_iff_associated]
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

lemma qnorm_eq_prod_qPrimeDivisors {z : ZS3} (hz : z ≠ 0) :
    qnorm z = ∏ p ∈ qPrimeDivisors z, qnorm p ^ qVal z p := by
  have hass := associated_prod_qPrimeDivisors z hz
  rw [← qnorm_eq_of_associated hass, qnorm_prod]
  refine Finset.prod_congr rfl fun p _ => qnorm_pow p _

lemma squarefree_iff_qVal_le_one {z : ZS3} (hz : z ≠ 0) :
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
    set p := toRep p0
    have hp1 : IsRep p := toRep_isRep hp0.ne_zero
    have hp2 : Prime p := (toRep_associated p0).prime_iff.mpr hp0
    have hpx : p ∣ x := (toRep_associated p0).dvd_iff_dvd_left.mpr hp0_dvd
    have hp2z : p ^ 2 ∣ z := dvd_trans (by rw [sq]; exact mul_dvd_mul hpx hpx) hx
    have hmem : p ∈ qPrimeDivisors z :=
      (mem_qPrimeDivisors hz).mpr ⟨hp1, hp2, dvd_trans (dvd_pow_self p (by norm_num)) hp2z⟩
    have h2 : 2 ≤ qVal z p := (pow_dvd_iff_le_qVal hz hp2 2).mp hp2z
    have h1 := hle p hmem
    omega

/-- Möbius inversion identity: `∑ e ∈ qDivisors z, qMu e = if IsUnit z then 1 else 0`. -/
lemma sum_qDivisors_qMu {z : ZS3} (hz : z ≠ 0) :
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
    refine Finset.sum_bij (fun S _ => toRep (∏ p ∈ S, p)) ?_ ?_ ?_ ?_
    · intro S hS
      have hsub := Finset.mem_powerset.mp hS
      have hne : (∏ p ∈ S, p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1.ne_zero
      have hprim := toRep_isRep hne
      have hdvd : toRep (∏ p ∈ S, p) ∣ z := by
        rw [(toRep_associated _).dvd_iff_dvd_left]
        have h1 : (∏ p ∈ S, p) ∣ ∏ p ∈ qPrimeDivisors z, p ^ qVal z p := by
          calc (∏ p ∈ S, p) ∣ ∏ p ∈ S, p ^ qVal z p := Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
                dvd_pow_self p ((qVal_pos_iff hz ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1).mpr
                  ((mem_qPrimeDivisors hz).mp (hsub hp)).2.2).ne'
            _ ∣ ∏ p ∈ qPrimeDivisors z, p ^ qVal z p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
        exact dvd_trans h1 (associated_prod_qPrimeDivisors z hz).dvd
      have hsq : Squarefree (toRep (∏ p ∈ S, p)) := by
        rw [squarefree_iff_qVal_le_one hprim.ne_zero]
        intro q hq
        have hq1 := ((mem_qPrimeDivisors hprim.ne_zero).mp hq).1
        have hq2 := ((mem_qPrimeDivisors hprim.ne_zero).mp hq).2.1
        rw [qVal_toRep hne hq2, qVal_prod (fun p hp => ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1.ne_zero) hq2]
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
          rw [← qVal_toRep hne1 hq2, heq, qVal_toRep hne2 hq2]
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
      exact (toRep_eq_iff_associated.mpr (associated_prod_qPrimeDivisors e hep.ne_zero)).trans
        (toRep_eq_of_isRep hep)
    · intro S hS
      have hsub := Finset.mem_powerset.mp hS
      have hne : (∏ p ∈ S, p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1.ne_zero
      have hprim := toRep_isRep hne
      have hsq : Squarefree (toRep (∏ p ∈ S, p)) := by
        rw [squarefree_iff_qVal_le_one hprim.ne_zero]
        intro q hq
        have hq1 := ((mem_qPrimeDivisors hprim.ne_zero).mp hq).1
        have hq2 := ((mem_qPrimeDivisors hprim.ne_zero).mp hq).2.1
        rw [qVal_toRep hne hq2, qVal_prod (fun p hp => ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1.ne_zero) hq2]
        have hterm : ∀ p ∈ S, qVal p q = if p = q then 1 else 0 := fun p hp => by
          by_cases hpq : p = q
          · subst hpq; simp [qVal_self_of_prime hq2]
          · simp [hpq, qVal_prime_of_ne ((mem_qPrimeDivisors hz).mp (hsub hp)).1
              ((mem_qPrimeDivisors hz).mp (hsub hp)).2.1 hq1 hq2 hpq]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs <;> omega
      have hpf : qPrimeDivisors (toRep (∏ p ∈ S, p)) = S := by
        ext q
        rw [qPrimeDivisors_of_associated (toRep_associated _), mem_qPrimeDivisors hne]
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
    set p := toRep p0
    have hp_mem : p ∈ qPrimeDivisors z :=
      (mem_qPrimeDivisors hz).mpr ⟨toRep_isRep hp0.ne_zero,
        (toRep_associated p0).prime_iff.mpr hp0, (toRep_associated p0).dvd_iff_dvd_left.mpr hp0_dvd⟩
    have hpow : ∑ S ∈ (qPrimeDivisors z).powerset, (-1 : ℤ) ^ S.card =
        ∏ _q ∈ qPrimeDivisors z, ((-1 : ℤ) + (1 : ℤ)) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp [Finset.prod_const]
    rw [hpow]
    exact Finset.prod_eq_zero hp_mem (by norm_num)

/-- Von Mangoldt divisor identity: `∑ e ∈ qDivisors z, qLambda e = log(qnorm z)`. -/
lemma sum_qDivisors_qLambda {z : ZS3} (hz : z ≠ 0) :
    ∑ e ∈ qDivisors z, qLambda e = Real.log (qnorm z : ℝ) := by
  rw [qnorm_eq_prod_qPrimeDivisors hz, Nat.cast_prod, Real.log_prod (fun p hp => by
    have hpos : 0 < qnorm p := (qnorm_pos_iff p).mpr ((mem_qPrimeDivisors hz).mp hp).2.1.ne_zero
    exact_mod_cast pow_ne_zero (qVal z p) hpos.ne')]
  -- Partition divisors where qLambda ≠ 0 into pairs (p, k) with p ∈ qPrimeDivisors z and 1 ≤ k ≤ qVal z p
  let T : Finset (Σ p : ZS3, ℕ) := (qPrimeDivisors z).sigma (fun p => Finset.Icc 1 (qVal z p))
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
  refine Finset.sum_bij (fun t _ => toRep (t.1 ^ t.2)) ?_ ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_sigma.mp ht with ⟨hp, hk⟩
    rcases (mem_qPrimeDivisors hz).mp hp with ⟨hp1, hp2, _⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    have hne : t.1 ^ t.2 ≠ 0 := pow_ne_zero _ hp2.ne_zero
    have hdvd : toRep (t.1 ^ t.2) ∣ z :=
      (toRep_associated _).dvd_iff_dvd_left.mpr ((pow_dvd_iff_le_qVal hz hp2 t.2).mpr hk2)
    refine Finset.mem_filter.mpr ⟨(mem_qDivisors hz).mpr ⟨toRep_isRep hne, hdvd⟩, ?_⟩
    rw [qLambda_of_associated (toRep_associated _), qLambda_prime_pow hp2 hk1]
    exact (Real.log_pos (by exact_mod_cast (show 1 < qnorm t.1 by have := two_le_qnorm_of_prime hp2; omega))).ne'
  · intro t1 ht1 t2 ht2 heq
    rcases Finset.mem_sigma.mp ht1 with ⟨hp1, hk1⟩
    rcases Finset.mem_sigma.mp ht2 with ⟨hp2, hk2⟩
    have h1 := (mem_qPrimeDivisors hz).mp hp1
    have h2 := (mem_qPrimeDivisors hz).mp hp2
    have h1k := (Finset.mem_Icc.mp hk1).1
    have h2k := (Finset.mem_Icc.mp hk2).1
    have hass : Associated (t1.1 ^ t1.2) (t2.1 ^ t2.2) := toRep_eq_iff_associated.mp heq
    have hdvd : t1.1 ∣ t2.1 ^ t2.2 := dvd_trans (dvd_pow_self t1.1 (by omega)) hass.dvd
    have hass_p : Associated t1.1 t2.1 := associated_of_prime_dvd_prime h1.2.1 h2.2.1 (h1.2.1.dvd_of_dvd_pow hdvd)
    have hpeq : t1.1 = t2.1 := by
      rw [← toRep_eq_of_isRep h1.1, ← toRep_eq_of_isRep h2.1, toRep_eq_iff_associated]
      exact hass_p
    have hgn : qnorm t1.1 ^ t1.2 = qnorm t2.1 ^ t2.2 := by
      rw [← qnorm_pow, ← qnorm_pow, qnorm_eq_of_associated hass]
    rw [hpeq] at hgn
    have hkeq : t1.2 = t2.2 := Nat.pow_right_injective
      (by have := two_le_qnorm_of_prime h2.2.1; omega) hgn
    exact Sigma.ext hpeq (heq_of_eq hkeq)
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨hed, hlam⟩
    rcases (mem_qDivisors hz).mp hed with ⟨hep, hez⟩
    have hex : ∃ (p : ZS3) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) e := by
      by_contra hno; unfold qLambda at hlam; rw [dite_eq_right hno] at hlam; exact hlam rfl
    rcases hex with ⟨p, k, hp1, hp2, hk1, hass⟩
    have hpkz : p ^ k ∣ z := dvd_trans hass.dvd hez
    have hpz : p ∣ z := dvd_trans (dvd_pow_self p (by omega)) hpkz
    have hk_le : k ≤ qVal z p := (pow_dvd_iff_le_qVal hz hp2 k).mp hpkz
    refine ⟨⟨p, k⟩, Finset.mem_sigma.mpr ⟨(mem_qPrimeDivisors hz).mpr ⟨hp1, hp2, hpz⟩,
      Finset.mem_Icc.mpr ⟨hk1, hk_le⟩⟩, ?_⟩
    rw [← toRep_eq_of_isRep hep, toRep_eq_iff_associated]
    exact hass
  · intro t ht
    rcases Finset.mem_sigma.mp ht with ⟨hp, hk⟩
    have hp2 := ((mem_qPrimeDivisors hz).mp hp).2.1
    have hk1 := (Finset.mem_Icc.mp hk).1
    rw [qLambda_of_associated (toRep_associated _), qLambda_prime_pow hp2 hk1]

abbrev square11 (q : ℕ) : Prop :=
  q % 11 = 1 ∨ q % 11 = 3 ∨ q % 11 = 4 ∨ q % 11 = 5 ∨ q % 11 = 9

abbrev nonsquare11 (q : ℕ) : Prop :=
  q % 11 = 2 ∨ q % 11 = 6 ∨ q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10

abbrev split44 (q : ℕ) : Prop :=
  (q % 4 = 1 ∧ square11 q) ∨ (q % 4 = 3 ∧ nonsquare11 q)

abbrev inert44 (q : ℕ) : Prop :=
  (q % 4 = 1 ∧ nonsquare11 q) ∨ (q % 4 = 3 ∧ square11 q)

lemma mod11_cases {q : ℕ} (hq : ¬ 11 ∣ q) : square11 q ∨ nonsquare11 q := by
  unfold square11 nonsquare11
  omega

lemma prime_mod_44_cases {q : ℕ} (hq : Nat.Prime q) (h2 : q ≠ 2) (h11 : q ≠ 11) :
    split44 q ∨ inert44 q := by
  have hn2 : ¬ 2 ∣ q := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
  have hn11 : ¬ 11 ∣ q := fun h =>
    h11 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hq).mp h).symm
  have hodd : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases hodd with ha | ha <;> rcases mod11_cases hn11 with hb | hb
  · exact Or.inl (Or.inl ⟨ha, hb⟩)
  · exact Or.inr (Or.inl ⟨ha, hb⟩)
  · exact Or.inr (Or.inr ⟨ha, hb⟩)
  · exact Or.inl (Or.inr ⟨ha, hb⟩)

private def chi44Int (x : ZMod 44) : ℤ :=
  if split44 x.val then 1 else if inert44 x.val then -1 else 0

set_option maxHeartbeats 2000000 in
private lemma chi44Int_mul : ∀ x y : ZMod 44, chi44Int (x * y) = chi44Int x * chi44Int y := by
  decide +kernel

def chi44 : DirichletCharacter ℂ 44 where
  toFun x := (chi44Int x : ℂ)
  map_one' := by exact_mod_cast (by decide : chi44Int 1 = 1)
  map_mul' a b := by
    have h := congrArg (Int.cast (R := ℂ)) (chi44Int_mul a b)
    simpa only [Int.cast_mul] using h
  map_nonunit' a ha := by
    have hint : ∀ x : ZMod 44, chi44Int x ≠ 0 → x * x ^ 9 = 1 := by decide
    by_contra h
    have h' : chi44Int a ≠ 0 := by
      intro h0
      apply h
      show ((chi44Int a : ℤ) : ℂ) = 0
      rw [h0, Int.cast_zero]
    exact ha ⟨⟨a, a ^ 9, hint a h', (mul_comm _ _).trans (hint a h')⟩, rfl⟩

private lemma chi44_coe (x : ZMod 44) : chi44 x = ((chi44Int x : ℤ) : ℂ) := rfl

private lemma chi44_thirteen : chi44 (13 : ZMod 44) = -1 := by
  rw [chi44_coe]; exact_mod_cast (by decide : chi44Int 13 = -1)

private lemma chi44_twentyThree : chi44 (23 : ZMod 44) = -1 := by
  rw [chi44_coe]; exact_mod_cast (by decide : chi44Int 23 = -1)

lemma chi44_ne_one : chi44 ≠ 1 := by
  intro h
  have h2 := congrArg (fun f : DirichletCharacter ℂ 44 => f (13 : ZMod 44)) h
  have hR : (1 : DirichletCharacter ℂ 44) (13 : ZMod 44) = 1 :=
    MulChar.one_apply ⟨⟨13, 17, by decide, by decide⟩, rfl⟩
  simp only [chi44_thirteen, hR] at h2
  norm_num at h2

lemma chi44_sq : chi44 ^ 2 = 1 := by
  ext u
  have hnon : chi44 (u : ZMod 44) ≠ 0 := (u.isUnit.map chi44).ne_zero
  rw [pow_two, MulChar.mul_apply, MulChar.one_apply u.isUnit, chi44_coe]
  rw [chi44_coe] at hnon
  unfold chi44Int at hnon ⊢
  split_ifs at * <;> norm_num at *

lemma chi44_isPrimitive : chi44.IsPrimitive := by
  unfold DirichletCharacter.IsPrimitive
  have hdvd := DirichletCharacter.conductor_dvd_level chi44
  have hfac := DirichletCharacter.factorsThrough_conductor chi44
  have key : ∀ (e : ℕ) (u : (ZMod 44)ˣ), chi44.FactorsThrough e →
      (ZMod.cast (u : ZMod 44) : ZMod e) = 1 → chi44 (u : ZMod 44) = 1 := by
    rintro e u ⟨h, χ₀, hχ₀⟩ hu
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ h u
    rw [← hχ₀, hu, map_one] at h1
    exact h1
  have h13 : ∀ e : ℕ, chi44.FactorsThrough e →
      (ZMod.cast (13 : ZMod 44) : ZMod e) ≠ 1 := by
    intro e hf hc
    have h1 := key e ⟨13, 17, by decide, by decide⟩ hf hc
    rw [chi44_thirteen] at h1
    norm_num at h1
  have h23 : ∀ e : ℕ, chi44.FactorsThrough e →
      (ZMod.cast (23 : ZMod 44) : ZMod e) ≠ 1 := by
    intro e hf hc
    have h1 := key e ⟨23, 23, by decide, by decide⟩ hf hc
    rw [chi44_twentyThree] at h1
    norm_num at h1
  generalize chi44.conductor = c at hdvd hfac ⊢
  have hle : c ≤ 44 := Nat.le_of_dvd (by norm_num) hdvd
  have hcases : ∀ m : ℕ, m < 45 → m ∣ 44 →
      m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 11 ∨ m = 22 ∨ m = 44 := by decide
  rcases hcases c (by omega) hdvd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by decide) (h13 1 hfac)
  · exact absurd (by decide) (h13 2 hfac)
  · exact absurd (by decide) (h13 4 hfac)
  · exact absurd (by decide) (h23 11 hfac)
  · exact absurd (by decide) (h23 22 hfac)
  · rfl

lemma chi44_apply_nat (n : ℕ) :
    chi44 (n : ZMod 44) =
      if split44 n then 1 else if inert44 n then -1 else 0 := by
  rw [chi44_coe, chi44Int, ZMod.val_natCast]
  have h4 : n % 44 % 4 = n % 4 := by omega
  have h11 : n % 44 % 11 = n % 11 := by omega
  simp only [split44, inert44, square11, nonsquare11, h4, h11]
  split_ifs <;> simp

lemma qnorm_natCast (n : ℕ) : qnorm (n : ZS3) = n ^ 2 := by
  unfold qnorm
  rw [Zsqrtd.norm_natCast, ← sq, ← Nat.cast_pow, Int.natAbs_natCast]

private lemma emb1_natCast (n : ℕ) : emb1 (n : ZS3) = (n : ℝ) := by
  simp [emb1]

private lemma emb2_natCast (n : ℕ) : emb2 (n : ZS3) = (n : ℝ) := by
  simp [emb2]

lemma isRep_natCast {n : ℕ} (hn : 0 < n) : IsRep (n : ZS3) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hE : (1 : ℝ) < etaR ^ 2 := one_lt_pow₀ one_lt_etaR (by norm_num)
  unfold IsRep
  rw [emb1_natCast, emb2_natCast, abs_of_pos hnR]
  exact ⟨hnR, le_rfl, by nlinarith⟩

lemma isPrimary_natCast {n : ℕ} (hn : 0 < n) : IsPrimary (n : ZS3) := by
  refine ⟨isRep_natCast hn, ?_⟩
  rw [Zsqrtd.norm_natCast]
  have : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  positivity

/-- Any element of `ZS3` whose norm is a rational prime is prime in `ZS3`. -/
lemma prime_of_prime_qnorm {p : ZS3} (hp : Nat.Prime (qnorm p)) : Prime p := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨(qnorm_eq_one_iff p).not.mp hp.ne_one, fun a b hab => ?_⟩
  have hmul : qnorm p = qnorm a * qnorm b := by rw [hab, qnorm_mul]
  rcases hp.eq_one_or_self_of_dvd (qnorm a) ⟨qnorm b, hmul⟩ with h1 | hself
  · left; exact (qnorm_eq_one_iff a).mp h1
  · right
    have hb1 : qnorm b = 1 := by
      rw [hself] at hmul; exact Nat.eq_of_mul_eq_mul_left hp.pos (hmul.symm.trans (mul_one _).symm)
    exact (qnorm_eq_one_iff b).mp hb1

def pi2 : ZS3 := ⟨3, 1⟩

def pi11 : ZS3 := ⟨0, 1⟩

lemma qnorm_pi2 : qnorm pi2 = 2 := by
  have h : pi2.norm = -2 := by norm_num [pi2, Zsqrtd.norm_def]
  unfold qnorm; rw [h]; rfl

lemma qnorm_pi11 : qnorm pi11 = 11 := by
  have h : pi11.norm = -11 := by norm_num [pi11, Zsqrtd.norm_def]
  unfold qnorm; rw [h]; rfl

lemma isRep_pi2 : IsRep pi2 := by
  have h1 : emb1 pi2 = 3 + Real.sqrt 11 := by norm_num [emb1, pi2]
  have h2 : emb2 pi2 = 3 - Real.sqrt 11 := by norm_num [emb2, pi2]
  have hs := sqrt3_gt
  have hE : etaR = 10 + 3 * Real.sqrt 11 := rfl
  unfold IsRep
  rw [h1, h2, abs_of_neg (by linarith)]
  refine ⟨by linarith, by linarith, ?_⟩
  have he : (10 : ℝ) < etaR := by linarith
  have hmul : 100 * (-(3 - Real.sqrt 11)) ≤ etaR ^ 2 * (-(3 - Real.sqrt 11)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  linarith only [hs, hmul]

lemma isRep_pi11 : IsRep pi11 := by
  have h1 : emb1 pi11 = Real.sqrt 11 := by simp [emb1, pi11]
  have h2 : emb2 pi11 = -Real.sqrt 11 := by simp [emb2, pi11]
  have hs := sqrt3_pos
  have hE : (1 : ℝ) < etaR ^ 2 := one_lt_pow₀ one_lt_etaR (by norm_num)
  unfold IsRep
  rw [h1, h2, abs_neg, abs_of_pos hs]
  exact ⟨hs, le_rfl, by nlinarith⟩

lemma prime_pi2 : Prime pi2 := prime_of_prime_qnorm (by rw [qnorm_pi2]; decide)

lemma prime_pi11 : Prime pi11 := prime_of_prime_qnorm (by rw [qnorm_pi11]; decide)

/-- `pi2 ^ 2 = 2 * eta`. -/
lemma pi2_sq : pi2 ^ 2 = 2 * eta := by
  ext <;> norm_num [pi2, eta, sq]

/-- `pi11 ^ 2 = 11`. -/
lemma pi11_sq : pi11 ^ 2 = 11 := by
  ext <;> norm_num [pi11, sq]

lemma associated_pi2_sq_two : Associated (pi2 ^ 2) (2 : ZS3) := by
  rw [pi2_sq]
  exact associated_mul_unit_left 2 eta isUnit_eta

lemma associated_pi11_sq_eleven : Associated (pi11 ^ 2) (11 : ZS3) := by
  rw [pi11_sq]

lemma norm_emod_eleven (z : ZS3) :
    z.norm % 11 = 0 ∨ z.norm % 11 = 1 ∨ z.norm % 11 = 3 ∨ z.norm % 11 = 4 ∨
    z.norm % 11 = 5 ∨ z.norm % 11 = 9 := by
  let r := z.re % 11
  let a := z.re / 11
  have hre : z.re = 11 * a + r := by dsimp [a, r]; omega
  have hr0 : 0 ≤ r := by dsimp [r]; omega
  have hr1 : r ≤ 10 := by dsimp [r]; omega
  obtain ⟨t, ht⟩ : ∃ t : ℤ, z.norm = 11 * t + r ^ 2 :=
    ⟨11 * a ^ 2 + 2 * a * r - z.im ^ 2, by rw [zs3_norm_def, hre]; ring⟩
  clear hre
  interval_cases r <;> norm_num at ht <;> omega

lemma norm_emod_four (z : ZS3) :
    Int.emod z.norm 4 = 0 ∨ Int.emod z.norm 4 = 1 ∨ Int.emod z.norm 4 = 2 := by
  obtain ⟨a, r, hre, hr⟩ : ∃ a r : ℤ, z.re = 2 * a + r ∧ (r = 0 ∨ r = 1) :=
    ⟨z.re / 2, z.re % 2, by omega, by omega⟩
  obtain ⟨b, s, him, hs⟩ : ∃ b s : ℤ, z.im = 2 * b + s ∧ (s = 0 ∨ s = 1) :=
    ⟨z.im / 2, z.im % 2, by omega, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, z.norm = 4 * t + r ^ 2 - 11 * s ^ 2 :=
    ⟨a ^ 2 + a * r - 11 * b ^ 2 - 11 * b * s, by rw [zs3_norm_def, hre, him]; ring⟩
  show z.norm % 4 = 0 ∨ z.norm % 4 = 1 ∨ z.norm % 4 = 2
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num at ht <;> omega


lemma qnorm_ne_of_inert44 {q : ℕ} (hq : Nat.Prime q)
    (hmod : inert44 q) (z : ZS3) : qnorm z ≠ q := by
  intro hqn
  have hna : z.norm.natAbs = q := hqn
  have h11 := norm_emod_eleven z
  have h4 : z.norm % 4 = 0 ∨ z.norm % 4 = 1 ∨ z.norm % 4 = 2 := norm_emod_four z
  unfold inert44 square11 nonsquare11 at hmod
  omega

lemma prime_natCast_of_inert44 {q : ℕ} (hq : Nat.Prime q)
    (hmod : inert44 q) : Prime (q : ZS3) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨by rw [← qnorm_eq_one_iff, qnorm_natCast]; nlinarith [hq.two_le], fun a b hab => ?_⟩
  have hmul : q ^ 2 = qnorm a * qnorm b := by rw [← qnorm_natCast, hab, qnorm_mul]
  rcases (Nat.dvd_prime_pow hq).mp ⟨qnorm b, hmul⟩ with ⟨i, hi, ha⟩
  interval_cases i
  · left; exact (qnorm_eq_one_iff a).mp (by simpa using ha)
  · exfalso; exact qnorm_ne_of_inert44 hq hmod a (by simpa using ha)
  · right
    rw [ha] at hmul
    have hb1 : qnorm b = 1 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 2) (hmul.symm.trans (mul_one _).symm)
    exact (qnorm_eq_one_iff b).mp hb1

private lemma natCast_dvd_iff' {q : ℕ} {x : ZS3} :
    (q : ZS3) ∣ x ↔ (q : ℤ) ∣ x.re ∧ (q : ℤ) ∣ x.im := by
  have h := Zsqrtd.intCast_dvd (d := 11) (q : ℤ) x
  rwa [Int.cast_natCast] at h

private lemma intCast_eq_natAbs_or (n : ℤ) :
    ((n : ℤ) : ZS3) = ((n.natAbs : ℕ) : ZS3) ∨ ((n : ℤ) : ZS3) = -((n.natAbs : ℕ) : ZS3) := by
  rcases Int.natAbs_eq n with h | h
  · left
    have h1 := congrArg (Int.cast (R := ZS3)) h
    rwa [Int.cast_natCast] at h1
  · right
    have h1 := congrArg (Int.cast (R := ZS3)) h
    rwa [Int.cast_neg, Int.cast_natCast] at h1

/-- Every element divides its absolute norm (as an element of `ZS3`). -/
lemma dvd_natCast_qnorm_self (d : ZS3) : d ∣ ((qnorm d : ℕ) : ZS3) := by
  have h : d ∣ ((d.norm : ℤ) : ZS3) := ⟨star d, (zs3_mul_star d).symm⟩
  unfold qnorm
  rcases intCast_eq_natAbs_or d.norm with h1 | h1
  · rwa [h1] at h
  · rw [h1] at h; exact (dvd_neg).mp h

private lemma sq_eleven {r : ℕ} (h : r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9) :
    IsSquare (r : ZMod 11) := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma not_sq_eleven {r : ℕ} (h : r = 2 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 10) :
    ¬ IsSquare (r : ZMod 11) := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

lemma isSquare_eleven_zmod_of_split {q : ℕ} (hq : Nat.Prime q)
    (hmod : split44 q) : IsSquare (11 : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hcast : ((q : ℕ) : ZMod 11) = ((q % 11 : ℕ) : ZMod 11) :=
    (ZMod.natCast_mod q 11).symm
  rw [show (11 : ZMod q) = ((11 : ℕ) : ZMod q) by norm_num]
  rcases hmod with ⟨h1, hs⟩ | ⟨h3, hn⟩
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := 11) h1 (by decide), hcast]
    exact sq_eleven hs
  · have hq11 : q ≠ 11 := by intro h; subst q; revert hn; decide
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := q) (q := 11) h3
      (by decide) hq11, hcast]
    exact not_sq_eleven hn

lemma exists_two_rep_primes_of_split {q : ℕ} (hq : Nat.Prime q)
    (hmod : split44 q) :
    ∃ p1 p2 : ZS3, p1 ≠ p2 ∧ IsRep p1 ∧ Prime p1 ∧ qnorm p1 = q ∧
      IsRep p2 ∧ Prime p2 ∧ qnorm p2 = q ∧ Associated (p1 * p2) (q : ZS3) ∧
      ∀ p : ZS3, IsRep p → Prime p → qnorm p = q → p = p1 ∨ p = p2 := by
  have hq2 : 2 ≤ q := hq.two_le
  have hqpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  rcases isSquare_eleven_zmod_of_split hq hmod with ⟨r0, hr0⟩
  set t : ℤ := (r0.val : ℤ) with ht_def
  have ht_sq : (q : ℤ) ∣ t ^ 2 - 11 := by
    have : NeZero q := ⟨hq.ne_zero⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have ht_eq : ((t : ℤ) : ZMod q) = r0 := by
      rw [ht_def, Int.cast_natCast, ZMod.natCast_zmod_val]
    push_cast
    rw [ht_eq, sq, ← hr0, sub_self]
  have hnorm_t : (⟨t, 1⟩ : ZS3).norm = t ^ 2 - 11 := by
    rw [zs3_norm_def]; ring
  -- So `(q : ZS3)` is not prime: it divides `⟨t, 1⟩ * star ⟨t, 1⟩` but neither factor.
  have hq_not_prime : ¬ Prime (q : ZS3) := by
    intro hqp
    have hdvd : (q : ZS3) ∣ (⟨t, 1⟩ : ZS3) * star ⟨t, 1⟩ := by
      rw [zs3_mul_star, hnorm_t, ← Int.cast_natCast (R := ZS3) q]
      exact (Zsqrtd.intCast_dvd_intCast _ _).mpr ht_sq
    rcases hqp.dvd_or_dvd hdvd with h1 | h2
    · have h : (q : ℤ) ∣ 1 := (natCast_dvd_iff'.mp h1).2
      have := Int.le_of_dvd one_pos h
      omega
    · have h : (q : ℤ) ∣ -1 := by
        have h' := (natCast_dvd_iff'.mp h2).2
        rwa [Zsqrtd.im_star] at h'
      have := Int.le_of_dvd one_pos ((dvd_neg).mp h)
      omega
  have hq_ne0 : (q : ZS3) ≠ 0 := by
    intro h; have := congrArg qnorm h; rw [qnorm_natCast, qnorm_zero] at this; nlinarith [hq.pos]
  have hq_nu : ¬ IsUnit (q : ZS3) := by
    rw [← qnorm_eq_one_iff, qnorm_natCast]; nlinarith [hq.two_le]
  obtain ⟨p0, hp0_irr, hp0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hq_nu hq_ne0
  have hp0 : Prime p0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp0_irr
  set p1 : ZS3 := toRep p0
  have hp1_prim : IsRep p1 := toRep_isRep hp0.ne_zero
  have hp1 : Prime p1 := (toRep_associated p0).prime_iff.mpr hp0
  have hp1_dvd : p1 ∣ (q : ZS3) := (toRep_associated p0).dvd_iff_dvd_left.mpr hp0_dvd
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
      have hass : Associated p1 (q : ZS3) := ⟨((qnorm_eq_one_iff c).mp hc1).unit, by
        rw [IsUnit.unit_spec, hc]⟩
      exact hq_not_prime (hass.prime_iff.mp hp1)
  set p2 : ZS3 := toRep (star p1)
  have hstar_ne0 : star p1 ≠ 0 := fun h0 => hp1.ne_zero (by
    have := congrArg star h0; simpa using this)
  have hp2_prim : IsRep p2 := toRep_isRep hstar_ne0
  have hp2_norm : qnorm p2 = q := by
    rw [qnorm_toRep, ← hp1_norm]; unfold qnorm; rw [Zsqrtd.norm_conj]
  have hp2 : Prime p2 := prime_of_prime_qnorm (hp2_norm ▸ hq)
  have hass_mul : Associated (p1 * p2) (q : ZS3) := by
    have h1 : Associated (p1 * p2) (p1 * star p1) :=
      (Associated.refl p1).mul_mul (toRep_associated (star p1))
    rw [zs3_mul_star] at h1
    have h2 : Associated ((p1.norm : ℤ) : ZS3) (q : ZS3) := by
      have hna : p1.norm.natAbs = q := hp1_norm
      rcases intCast_eq_natAbs_or p1.norm with h | h
      · rw [h, hna]
      · rw [h, hna]
        exact ⟨(isUnit_one.neg).unit, by simp⟩
    exact h1.trans h2
  have hne12 : p1 ≠ p2 := by
    intro heq
    have hass_star : Associated p1 (star p1) := by
      have h1 : Associated p2 (star p1) := toRep_associated (star p1)
      exact Eq.subst (motive := fun x => Associated x (star p1)) heq.symm h1
    have hp1_sub : p1 ∣ p1 - star p1 := dvd_sub (dvd_refl p1) hass_star.dvd
    have hsub_eq : p1 - star p1 = (⟨0, 2 * p1.im⟩ : ZS3) := by
      ext
      · simp only [Zsqrtd.re_sub, Zsqrtd.re_star]; ring
      · simp only [Zsqrtd.im_sub, Zsqrtd.im_star]; ring
    have hq_norm : (q : ℤ) ∣ p1.norm := by
      rw [Int.natCast_dvd]; exact dvd_of_eq hp1_norm.symm
    have hq_44 : (q : ℤ) ∣ 44 * p1.im ^ 2 := by
      have h := qnorm_dvd_of_dvd (hsub_eq ▸ hp1_sub)
      rw [hp1_norm] at h
      have h' : (q : ℤ) ∣ (⟨0, 2 * p1.im⟩ : ZS3).norm := Int.natCast_dvd.mpr h
      have hn : (⟨0, 2 * p1.im⟩ : ZS3).norm = -(44 * p1.im ^ 2) := by
        rw [zs3_norm_def]; ring
      rw [hn] at h'
      exact (dvd_neg).mp h'
    have hq_imZ : (q : ℤ) ∣ p1.im := by
      rcases hqpZ.dvd_or_dvd hq_44 with h44 | him2
      · exfalso
        have h44n : q ∣ 44 := by exact_mod_cast h44
        rw [show (44 : ℕ) = 2 ^ 2 * 11 by decide] at h44n
        rcases hq.dvd_mul.mp h44n with h2 | h11
        · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
          rw [he] at hmod; exact (by decide : ¬ split44 2) hmod
        · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp h11
          rw [he] at hmod; exact (by decide : ¬ split44 11) hmod
      · exact hqpZ.dvd_of_dvd_pow him2
    have hq_reZ : (q : ℤ) ∣ p1.re := by
      have h1 : (q : ℤ) ∣ p1.re ^ 2 := by
        have h2 : p1.re ^ 2 = p1.norm + 11 * p1.im ^ 2 := by rw [zs3_norm_def]; ring
        rw [h2]
        exact dvd_add hq_norm (dvd_mul_of_dvd_right (dvd_pow hq_imZ (by norm_num)) 11)
      exact hqpZ.dvd_of_dvd_pow h1
    have hqdvd_p1 : (q : ZS3) ∣ p1 := natCast_dvd_iff'.mpr ⟨hq_reZ, hq_imZ⟩
    have hq2_le : q ^ 2 ≤ q := by
      have hle := qnorm_le_of_dvd hp1.ne_zero hqdvd_p1
      rwa [qnorm_natCast, hp1_norm] at hle
    nlinarith [hq.two_le]
  refine ⟨p1, p2, hne12, hp1_prim, hp1, hp1_norm, hp2_prim, hp2, hp2_norm, hass_mul, ?_⟩
  intro p hp_prim hp hpn
  have hp_dvd_q : p ∣ (q : ZS3) := by
    have h1 : p ∣ ((qnorm p : ℕ) : ZS3) := dvd_natCast_qnorm_self p
    rwa [hpn] at h1
  have hp_dvd_mul : p ∣ p1 * p2 := hass_mul.dvd_iff_dvd_right.mpr hp_dvd_q
  rcases hp.dvd_or_dvd hp_dvd_mul with h1 | h2
  · left
    rw [← toRep_eq_of_isRep hp_prim, ← toRep_eq_of_isRep hp1_prim, toRep_eq_iff_associated]
    exact associated_of_prime_dvd_prime hp hp1 h1
  · right
    rw [← toRep_eq_of_isRep hp_prim, ← toRep_eq_of_isRep hp2_prim, toRep_eq_iff_associated]
    exact associated_of_prime_dvd_prime hp hp2 h2

/-- Every prime of `ZS3` divides a rational prime. -/
lemma exists_nat_prime_dvd_of_prime {p : ZS3} (hp2 : Prime p) :
    ∃ q : ℕ, Nat.Prime q ∧ p ∣ (q : ZS3) := by
  have h2 : 2 ≤ qnorm p := two_le_qnorm_of_prime hp2
  suffices h : ∀ n : ℕ, 1 ≤ n → p ∣ (n : ZS3) → ∃ q : ℕ, Nat.Prime q ∧ p ∣ (q : ZS3) from
    h (qnorm p) (by omega) (dvd_natCast_qnorm_self p)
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
    have hdvd' : p ∣ (q : ZS3) * (m : ZS3) := by rw [← Nat.cast_mul, ← hm]; exact hdvd
    rcases hp2.dvd_or_dvd hdvd' with h1 | h2
    · exact ⟨q, hq, h1⟩
    · have hm_lt : m < n := by
        have := hq.two_le; nlinarith
      exact ih m hm_lt hm_pos h2

lemma repPrime_dichotomy {p : ZS3} (hp1 : IsRep p) (hp2 : Prime p) :
    p = pi2 ∨ p = pi11 ∨
    (Nat.Prime (qnorm p) ∧ (split44 (qnorm p))) ∨
    (∃ q : ℕ, Nat.Prime q ∧ (inert44 q) ∧ p = (q : ZS3)) := by
  rcases exists_nat_prime_dvd_of_prime hp2 with ⟨q, hq, hpq⟩
  by_cases hq2 : q = 2
  · subst hq2
    left
    have hpq' : p ∣ (2 : ZS3) := by exact_mod_cast hpq
    have hp_dvd : p ∣ pi2 ^ 2 := associated_pi2_sq_two.dvd_iff_dvd_right.mpr hpq'
    have hass := associated_of_prime_dvd_prime hp2 prime_pi2 (hp2.dvd_of_dvd_pow hp_dvd)
    rw [← toRep_eq_of_isRep hp1, ← toRep_eq_of_isRep isRep_pi2, toRep_eq_iff_associated]
    exact hass
  by_cases hq3 : q = 11
  · subst hq3
    right; left
    have hpq' : p ∣ (11 : ZS3) := by exact_mod_cast hpq
    have hp_dvd : p ∣ pi11 ^ 2 := associated_pi11_sq_eleven.dvd_iff_dvd_right.mpr hpq'
    have hass := associated_of_prime_dvd_prime hp2 prime_pi11 (hp2.dvd_of_dvd_pow hp_dvd)
    rw [← toRep_eq_of_isRep hp1, ← toRep_eq_of_isRep isRep_pi11, toRep_eq_iff_associated]
    exact hass
  have hmod_cases := prime_mod_44_cases hq hq2 hq3
  right; right
  rcases hmod_cases with hsplit | hinert
  · left
    obtain ⟨p1, p2, _, hp1_prim, hp1p, hgn1, hp2_prim, hp2p, hgn2, hass_mul, _⟩ :=
      exists_two_rep_primes_of_split hq hsplit
    have hdvd_mul : p ∣ p1 * p2 := hass_mul.dvd_iff_dvd_right.mpr hpq
    rcases hp2.dvd_or_dvd hdvd_mul with h1 | h2
    · have hgn : qnorm p = q := by
        rw [qnorm_eq_of_associated (associated_of_prime_dvd_prime hp2 hp1p h1), hgn1]
      rw [hgn]; exact ⟨hq, hsplit⟩
    · have hgn : qnorm p = q := by
        rw [qnorm_eq_of_associated (associated_of_prime_dvd_prime hp2 hp2p h2), hgn2]
      rw [hgn]; exact ⟨hq, hsplit⟩
  · right
    have hqp : Prime (q : ZS3) := prime_natCast_of_inert44 hq hinert
    have hass := associated_of_prime_dvd_prime hp2 hqp hpq
    refine ⟨q, hq, hinert, ?_⟩
    rw [← toRep_eq_of_isRep hp1, ← toRep_eq_of_isRep (isRep_natCast hq.pos),
      toRep_eq_iff_associated]
    exact hass

end

end ZS3Mitsui
