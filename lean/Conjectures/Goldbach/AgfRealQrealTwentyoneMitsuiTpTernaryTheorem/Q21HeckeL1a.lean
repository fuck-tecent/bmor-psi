import Mathlib
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Arithmetic

-- Apache-2.0. Adapted for the totally positive ternary theorem in discriminant 21.
-- Adapted from jiazhenz026, goldbach-proofs, AntZsqrt3RademacherMitsuiTernary,
-- revision b14ada53228d59e2661e74f85d35b9da774ed4db.
-- Adapted from zc635, goldbach-proofs, AntQgold5RademacherMitsuiObstructionFreeTernary,
-- revision af7eef3704114b0076e335a928102ff6200cab17.

namespace Q21Mitsui

open scoped BigOperators Classical

noncomputable section

def qVal (z p : Q21) : ℕ :=
  if z ≠ 0 ∧ Prime p then
    ((Finset.range (qnorm z + 1)).filter (fun k => p ^ k ∣ z)).max' ⟨0, by simp⟩
  else 0

lemma qnorm_le_of_dvd {a b : Q21} (hb : b ≠ 0) (h : a ∣ b) : qnorm a ≤ qnorm b :=
  Nat.le_of_dvd ((qnorm_pos_iff b).mpr hb) (qnorm_dvd_of_dvd h)

lemma pow_qVal_dvd {z p : Q21} (hz : z ≠ 0) (hp : Prime p) : p ^ qVal z p ∣ z := by
  have hcond : z ≠ 0 ∧ Prime p := ⟨hz, hp⟩
  have hq : qVal z p = ((Finset.range (qnorm z + 1)).filter (fun k => p ^ k ∣ z)).max' ⟨0, by simp⟩ := by
    simp [qVal, hcond]
  rw [hq]
  have hmem := Finset.max'_mem ((Finset.range (qnorm z + 1)).filter (fun k => p ^ k ∣ z)) ⟨0, by simp⟩
  exact (Finset.mem_filter.mp hmem).2

lemma pow_dvd_iff_le_qVal {z p : Q21} (hz : z ≠ 0) (hp : Prime p) (k : ℕ) :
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

lemma qVal_pos_iff {z p : Q21} (hz : z ≠ 0) (hp : Prime p) : 0 < qVal z p ↔ p ∣ z := by
  have h := pow_dvd_iff_le_qVal hz hp 1
  simp only [pow_one] at h; rw [h]; omega

lemma qVal_mul {x y p : Q21} (hx : x ≠ 0) (hy : y ≠ 0) (hp : Prime p) :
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

lemma qVal_pow {z p : Q21} (hz : z ≠ 0) (hp : Prime p) (k : ℕ) :
    qVal (z ^ k) p = k * qVal z p := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    by_contra hne
    have : p ∣ 1 := (qVal_pos_iff one_ne_zero hp).mp (Nat.pos_of_ne_zero hne)
    exact hp.not_isUnit (isUnit_of_dvd_one this)
  | succ k ih =>
    rw [pow_succ, qVal_mul (pow_ne_zero k hz) hz hp, ih, Nat.succ_mul]

lemma qVal_of_associated {x y p : Q21} (hx : x ≠ 0) (hp : Prime p) (h : Associated x y) :
    qVal x p = qVal y p := by
  have hy : y ≠ 0 := fun h0 => hx (by rcases h.symm with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact hu.symm)
  apply le_antisymm
  · rw [← pow_dvd_iff_le_qVal hy hp, ← h.dvd_iff_dvd_right]; exact pow_qVal_dvd hx hp
  · rw [← pow_dvd_iff_le_qVal hx hp, h.dvd_iff_dvd_right]; exact pow_qVal_dvd hy hp

lemma qVal_toRep {z p : Q21} (hz : z ≠ 0) (hp : Prime p) :
    qVal (toRep z) p = qVal z p :=
  qVal_of_associated (toRep_isRep hz).ne_zero hp (toRep_associated z)

lemma qVal_self_of_prime {p : Q21} (hp : Prime p) : qVal p p = 1 := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have hd : p ^ 2 ∣ p := (pow_dvd_iff_le_qVal hp.ne_zero hp 2).mpr hgt
    have hgn : qnorm p ^ 2 ≤ qnorm p := by rw [← qnorm_pow]; exact qnorm_le_of_dvd hp.ne_zero hd
    have h4 := two_le_qnorm_of_prime hp
    nlinarith
  · exact (pow_dvd_iff_le_qVal hp.ne_zero hp 1).mp (by simp)

lemma qVal_eq_zero_of_not_mem {z p : Q21} (hz : z ≠ 0) (hpp : IsRep p) (hp : Prime p)
    (hnot : p ∉ qPrimeDivisors z) : qVal z p = 0 := by
  by_contra hne
  have hd : p ∣ z := (qVal_pos_iff hz hp).mp (Nat.pos_of_ne_zero hne)
  exact hnot ((mem_qPrimeDivisors hz).mpr ⟨hpp, hp, hd⟩)

lemma qVal_prime_of_ne {p q : Q21} (hp1 : IsRep p) (hp2 : Prime p)
    (hq1 : IsRep q) (hq2 : Prime q) (hne : p ≠ q) : qVal p q = 0 := by
  by_contra h0
  have hd : q ∣ p := (qVal_pos_iff hp2.ne_zero hq2).mp (Nat.pos_of_ne_zero h0)
  have hass := associated_of_prime_dvd_prime hq2 hp2 hd
  apply hne
  rw [← toRep_eq_of_isRep hp1, ← toRep_eq_of_isRep hq1, toRep_eq_iff_associated]
  exact hass.symm

lemma qVal_prod {ι : Type*} {s : Finset ι} {f : ι → Q21} {p : Q21}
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

lemma qnorm_prod {ι : Type*} (s : Finset ι) (f : ι → Q21) :
    qnorm (∏ i ∈ s, f i) = ∏ i ∈ s, qnorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, qnorm_mul, ih]

lemma associated_prod_qPrimeDivisors (z : Q21) (hz : z ≠ 0) :
    Associated (∏ p ∈ qPrimeDivisors z, p ^ qVal z p) z := by
  suffices h : ∀ N : ℕ, ∀ w : Q21, w ≠ 0 → qnorm w ≤ N →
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
      set p : Q21 := toRep p0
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

lemma qnorm_eq_prod_qPrimeDivisors {z : Q21} (hz : z ≠ 0) :
    qnorm z = ∏ p ∈ qPrimeDivisors z, qnorm p ^ qVal z p := by
  have hass := associated_prod_qPrimeDivisors z hz
  rw [← qnorm_eq_of_associated hass, qnorm_prod]
  refine Finset.prod_congr rfl fun p _ => qnorm_pow p _

lemma squarefree_iff_qVal_le_one {z : Q21} (hz : z ≠ 0) :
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

lemma sum_qDivisors_qMu {z : Q21} (hz : z ≠ 0) :
    ∑ e ∈ qDivisors z, qMu e = if IsUnit z then 1 else 0 := by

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

lemma sum_qDivisors_qLambda {z : Q21} (hz : z ≠ 0) :
    ∑ e ∈ qDivisors z, qLambda e = Real.log (qnorm z : ℝ) := by
  rw [qnorm_eq_prod_qPrimeDivisors hz, Nat.cast_prod, Real.log_prod (fun p hp => by
    have hpos : 0 < qnorm p := (qnorm_pos_iff p).mpr ((mem_qPrimeDivisors hz).mp hp).2.1.ne_zero
    exact_mod_cast pow_ne_zero (qVal z p) hpos.ne')]

  let T : Finset (Σ p : Q21, ℕ) := (qPrimeDivisors z).sigma (fun p => Finset.Icc 1 (qVal z p))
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
    have hex : ∃ (p : Q21) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) e := by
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

private def chi21Int (x : ZMod 21) : ℤ :=
  match x.val with
  | 1 => 1
  | 4 => 1
  | 5 => 1
  | 16 => 1
  | 17 => 1
  | 20 => 1
  | 2 => -1
  | 8 => -1
  | 10 => -1
  | 11 => -1
  | 13 => -1
  | 19 => -1
  | _ => 0
def chi21 : DirichletCharacter ℂ 21 where
  toFun x := (chi21Int x : ℂ)
  map_one' := by exact_mod_cast (by decide : chi21Int 1 = 1)
  map_mul' a b := by
    have hint : ∀ x y : ZMod 21, chi21Int (x * y) = chi21Int x * chi21Int y := by decide
    have h := congrArg (Int.cast (R := ℂ)) (hint a b)
    simpa only [Int.cast_mul] using h
  map_nonunit' a ha := by
    have hint : ∀ x : ZMod 21, chi21Int x ≠ 0 → x * (x ^ 5) = 1 := by decide
    by_contra h
    have h' : chi21Int a ≠ 0 := by
      intro h0
      apply h
      show ((chi21Int a : ℤ) : ℂ) = 0
      rw [h0, Int.cast_zero]
    exact ha ⟨⟨a, a ^ 5, hint a h', by rw [mul_comm]; exact hint a h'⟩, rfl⟩

private lemma chi21_coe (x : ZMod 21) : chi21 x = ((chi21Int x : ℤ) : ℂ) := rfl

private lemma chi21_neg_10 : chi21 (10 : ZMod 21) = -1 := by
  rw [chi21_coe]; exact_mod_cast (by decide : chi21Int 10 = -1)

private lemma chi21_neg_8 : chi21 (8 : ZMod 21) = -1 := by
  rw [chi21_coe]; exact_mod_cast (by decide : chi21Int 8 = -1)

lemma chi21_ne_one : chi21 ≠ 1 := by
  intro h
  have h2 := congrArg (fun f : DirichletCharacter ℂ 21 => f (8 : ZMod 21)) h
  have hR : (1 : DirichletCharacter ℂ 21) (8 : ZMod 21) = 1 :=
    MulChar.one_apply ⟨⟨8, 8, by decide, by decide⟩, rfl⟩
  simp only [chi21_neg_8, hR] at h2
  norm_num at h2

lemma chi21_sq : chi21 ^ 2 = 1 := by
  ext u
  have hsq : ∀ x y : ZMod 21, x * y = 1 → chi21Int x * chi21Int x = 1 := by decide
  rw [pow_two, MulChar.mul_apply, MulChar.one_apply u.isUnit, chi21_coe]
  exact_mod_cast hsq (u : ZMod 21) ((u⁻¹ : (ZMod 21)ˣ) : ZMod 21) (by simp)

lemma chi21_isPrimitive : chi21.IsPrimitive := by
  unfold DirichletCharacter.IsPrimitive
  have hdvd := DirichletCharacter.conductor_dvd_level chi21
  have hfac := DirichletCharacter.factorsThrough_conductor chi21
  have key : ∀ (e : ℕ) (u : (ZMod 21)ˣ), chi21.FactorsThrough e →
      (ZMod.cast (u : ZMod 21) : ZMod e) = 1 → chi21 (u : ZMod 21) = 1 := by
    rintro e u ⟨h, χ₀, hχ₀⟩ hu
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ h u
    rw [← hχ₀, hu, map_one] at h1
    exact h1
  have h10 : ∀ e : ℕ, chi21.FactorsThrough e →
      (ZMod.cast (10 : ZMod 21) : ZMod e) ≠ 1 := by
    intro e hf hc
    have h1 := key e ⟨10, 19, by decide, by decide⟩ hf hc
    rw [chi21_neg_10] at h1
    norm_num at h1
  have h8 : ∀ e : ℕ, chi21.FactorsThrough e →
      (ZMod.cast (8 : ZMod 21) : ZMod e) ≠ 1 := by
    intro e hf hc
    have h1 := key e ⟨8, 8, by decide, by decide⟩ hf hc
    rw [chi21_neg_8] at h1
    norm_num at h1
  generalize chi21.conductor = c at hdvd hfac ⊢
  have hle : c ≤ 21 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases c <;> try omega
  · exact absurd (by decide) (h10 1 hfac)
  · exact absurd (by decide) (h10 3 hfac)
  · exact absurd (by decide) (h8 7 hfac)

lemma chi21_apply_nat (n : ℕ) :
    chi21 (n : ZMod 21) =
      if Nat.mod n 21 = 1 ∨ Nat.mod n 21 = 4 ∨ Nat.mod n 21 = 5 ∨ Nat.mod n 21 = 16 ∨ Nat.mod n 21 = 17 ∨ Nat.mod n 21 = 20 then 1
      else if Nat.mod n 21 = 2 ∨ Nat.mod n 21 = 8 ∨ Nat.mod n 21 = 10 ∨ Nat.mod n 21 = 11 ∨ Nat.mod n 21 = 13 ∨ Nat.mod n 21 = 19 then -1 else 0 := by
  have key : ∀ m : ℕ, m < 21 → chi21Int ((m : ℕ) : ZMod 21) =
      (if m = 1 ∨ m = 4 ∨ m = 5 ∨ m = 16 ∨ m = 17 ∨ m = 20 then 1 else if m = 2 ∨ m = 8 ∨ m = 10 ∨ m = 11 ∨ m = 13 ∨ m = 19 then -1 else 0 : ℤ) := by decide
  have hcast : (n : ZMod 21) = ((Nat.mod n 21 : ℕ) : ZMod 21) := (ZMod.natCast_mod n 21).symm
  have hlt : Nat.mod n 21 < 21 := Nat.mod_lt n (by norm_num)
  rw [hcast, chi21_coe, key _ hlt]
  split_ifs <;> simp

def Split21 (q : ℕ) : Prop := q % 21 = 1 ∨ q % 21 = 4 ∨ q % 21 = 5 ∨ q % 21 = 16 ∨ q % 21 = 17 ∨ q % 21 = 20
def Inert21 (q : ℕ) : Prop := q % 21 = 2 ∨ q % 21 = 8 ∨ q % 21 = 10 ∨ q % 21 = 11 ∨ q % 21 = 13 ∨ q % 21 = 19

lemma prime_mod_twentyone_cases {q : ℕ} (hq : Nat.Prime q) (h7 : q ≠ 7) (h3 : q ≠ 3) :
    Split21 q ∨ Inert21 q := by
  have hn7 : ¬ 7 ∣ q := fun h => h7 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hq).mp h).symm
  have hn3 : ¬ 3 ∣ q := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm
  unfold Split21 Inert21
  omega

lemma isSquare_twentyone_zmod_of_split {q : ℕ} (hq : Nat.Prime q)
    (hmod : Split21 q) : IsSquare (21 : ZMod q) := by
  unfold Split21 at hmod
  have hqodd : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
  have : Fact q.Prime := ⟨hq⟩
  have hs : legendreSym q (21 : ℕ) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym,
      jacobiSym.quadratic_reciprocity_one_mod_four (by decide) hqodd,
      jacobiSym.mod_left, ← Int.natCast_mod]
    rcases hmod with h | h | h | h | h | h <;> rw [h] <;> norm_num
  have hn : (((21 : ℕ) : ℤ) : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 21 := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h)
    have hd' : q ∣ 3 * 7 := hd
    rcases hq.dvd_or_dvd hd' with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h; omega
  simpa using (legendreSym.eq_one_iff q hn).mp hs

lemma qnorm_natCast (n : ℕ) : qnorm (n : Q21) = n ^ 2 := by
  unfold qnorm
  have h : ((n : Q21)).norm = (n : ℤ) ^ 2 := by
    simp [QuadraticAlgebra.norm_def, sq]
  rw [h, ← Nat.cast_pow, Int.natAbs_natCast]

private lemma emb1_natCast (n : ℕ) : emb1 (n : Q21) = (n : ℝ) := by
  simp [emb1]

private lemma emb2_natCast (n : ℕ) : emb2 (n : Q21) = (n : ℝ) := by
  simp [emb2]

lemma isRep_natCast {n : ℕ} (hn : 0 < n) : IsRep (n : Q21) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hE : (1 : ℝ) < etaR ^ 2 := one_lt_pow₀ one_lt_etaR (by norm_num)
  unfold IsRep
  rw [emb1_natCast, emb2_natCast, abs_of_pos hnR]
  exact ⟨hnR, le_rfl, by nlinarith⟩

lemma isPrimary_natCast {n : ℕ} (hn : 0 < n) : IsPrimary (n : Q21) := by
  refine ⟨isRep_natCast hn, ?_⟩
  simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
  simp only [mul_zero, add_zero, sub_zero]
  have : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  positivity

lemma prime_of_prime_qnorm {p : Q21} (hp : Nat.Prime (qnorm p)) : Prime p := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨(qnorm_eq_one_iff p).not.mp hp.ne_one, fun a b hab => ?_⟩
  have hmul : qnorm p = qnorm a * qnorm b := by rw [hab, qnorm_mul]
  rcases hp.eq_one_or_self_of_dvd (qnorm a) ⟨qnorm b, hmul⟩ with h1 | hself
  · left; exact (qnorm_eq_one_iff a).mp h1
  · right
    have hb1 : qnorm b = 1 := by
      rw [hself] at hmul; exact Nat.eq_of_mul_eq_mul_left hp.pos (hmul.symm.trans (mul_one _).symm)
    exact (qnorm_eq_one_iff b).mp hb1

def pi7 : Q21 := ⟨3, 1⟩

lemma norm_pi7 : pi7.norm = 7 := by
  norm_num [pi7, q21_norm_def]

lemma qnorm_pi7 : qnorm pi7 = 7 := by
  unfold qnorm; rw [norm_pi7]; rfl

lemma isRep_pi7 : IsRep pi7 := by
  have h1 : emb1 pi7 = 3 + phi := by norm_num [emb1, pi7]
  have h2 : emb2 pi7 = 3 + phiBar := by norm_num [emb2, pi7]
  have hE : (4:ℝ) < etaR := by unfold etaR; linarith [sqrt21_gt]
  have hE2 : (16:ℝ) < etaR^2 := by nlinarith
  have h3 : |emb2 pi7| > (1:ℝ)/2 := by
    rw [h2, abs_of_pos (by unfold phiBar; linarith [sqrt21_gt, sqrt21_lt])]
    unfold phiBar; linarith [sqrt21_gt, sqrt21_lt]
  unfold IsRep
  refine ⟨by rw [h1]; linarith [phi_pos], ?_, ?_⟩
  · rw [h1,h2,abs_le]; unfold phi phiBar; constructor <;> linarith [sqrt21_gt]
  · rw [h1]; nlinarith [phi_lt_three]

lemma prime_pi7 : Prime pi7 := prime_of_prime_qnorm (by rw [qnorm_pi7]; decide)

lemma pi7_sq : pi7 ^ 2 = 7 * eta := by
  apply QuadraticAlgebra.ext <;> rfl

lemma associated_pi7_sq_seven : Associated (pi7 ^ 2) (7 : Q21) := by
  rw [pi7_sq]
  exact associated_mul_unit_left 7 eta isUnit_eta

def pi3 : Q21 := ⟨1, 1⟩

lemma norm_pi3 : pi3.norm = -3 := by
  norm_num [pi3, q21_norm_def]

lemma qnorm_pi3 : qnorm pi3 = 3 := by
  unfold qnorm; rw [norm_pi3]; rfl

lemma isRep_pi3 : IsRep pi3 := by
  have h1 : emb1 pi3 = 1 + phi := by norm_num [emb1, pi3]
  have h2 : emb2 pi3 = 1 + phiBar := by norm_num [emb2, pi3]
  have hE : (4:ℝ) < etaR := by unfold etaR; linarith [sqrt21_gt]
  have hE2 : (16:ℝ) < etaR^2 := by nlinarith
  have h3 : |emb2 pi3| > (1:ℝ)/2 := by
    rw [h2, abs_of_neg (by unfold phiBar; linarith [sqrt21_gt, sqrt21_lt])]
    unfold phiBar; linarith [sqrt21_gt, sqrt21_lt]
  unfold IsRep
  refine ⟨by rw [h1]; linarith [phi_pos], ?_, ?_⟩
  · rw [h1,h2,abs_le]; unfold phi phiBar; constructor <;> linarith [sqrt21_gt]
  · rw [h1]; nlinarith [phi_lt_three]

lemma prime_pi3 : Prime pi3 := prime_of_prime_qnorm (by rw [qnorm_pi3]; decide)

lemma pi3_sq : pi3 ^ 2 = 3 * eta := by
  apply QuadraticAlgebra.ext <;> rfl

lemma associated_pi3_sq_three : Associated (pi3 ^ 2) (3 : Q21) := by
  rw [pi3_sq]
  exact associated_mul_unit_left 3 eta isUnit_eta

lemma norm_emod_three (z : Q21) : Int.emod z.norm 3 = 0 ∨ Int.emod z.norm 3 = 1 := by
  have H : ∀ x : ℤ, x^2 % 3 = 0 ∨ x^2 % 3 = 1 := by
    intro x; rw [sq, Int.mul_emod]
    have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with h|h|h <;> rw [h] <;> decide
  have ha : (2*z.re+z.im)^2 = 4*z.norm + 21*z.im^2 := by rw [q21_norm_def]; ring
  have hs := H (2*z.re+z.im)
  change z.norm % 3 = 0 ∨ z.norm % 3 = 1
  omega

lemma norm_emod_seven (z : Q21) :
    z.norm % 7 = 0 ∨ z.norm % 7 = 1 ∨ z.norm % 7 = 2 ∨ z.norm % 7 = 4 := by
  have H : ∀ x : ℤ, x^2 % 7 = 0 ∨ x^2 % 7 = 1 ∨ x^2 % 7 = 2 ∨ x^2 % 7 = 4 := by
    intro x; rw [sq, Int.mul_emod]
    have hm := Int.emod_nonneg x (by decide : (7:ℤ) ≠ 0)
    have hl := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 7)
    interval_cases x % 7 <;> decide
  have ha : (2*z.re+z.im)^2 = 4*z.norm + 21*z.im^2 := by rw [q21_norm_def]; ring
  have hs := H (2*z.re+z.im)
  omega

lemma qnorm_ne_of_inert {q : ℕ} (_hq : Nat.Prime q)
    (hmod : Inert21 q) (z : Q21) : qnorm z ≠ q := by
  intro hqn
  have hna : z.norm.natAbs = q := hqn
  have h3 : z.norm % 3 = 0 ∨ z.norm % 3 = 1 := norm_emod_three z
  have h7 := norm_emod_seven z
  unfold Inert21 at hmod
  omega

lemma prime_natCast_of_inert {q : ℕ} (hq : Nat.Prime q)
    (hmod : Inert21 q) : Prime (q : Q21) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨by rw [← qnorm_eq_one_iff, qnorm_natCast]; nlinarith [hq.two_le], fun a b hab => ?_⟩
  have hmul : q ^ 2 = qnorm a * qnorm b := by rw [← qnorm_natCast, hab, qnorm_mul]
  rcases (Nat.dvd_prime_pow hq).mp ⟨qnorm b, hmul⟩ with ⟨i, hi, ha⟩
  interval_cases i
  · left; exact (qnorm_eq_one_iff a).mp (by simpa using ha)
  · exfalso; exact qnorm_ne_of_inert hq hmod a (by simpa using ha)
  · right
    rw [ha] at hmul
    have hb1 : qnorm b = 1 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 2) (hmul.symm.trans (mul_one _).symm)
    exact (qnorm_eq_one_iff b).mp hb1

private lemma natCast_dvd_iff' {q : ℕ} {x : Q21} :
    (q : Q21) ∣ x ↔ (q : ℤ) ∣ x.re ∧ (q : ℤ) ∣ x.im := by
  constructor
  · rintro ⟨w, hw⟩
    have hre := congrArg QuadraticAlgebra.re hw
    have him := congrArg QuadraticAlgebra.im hw
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
      QuadraticAlgebra.im_natCast, zero_mul, add_zero, mul_zero] at hre him
    exact ⟨⟨w.re, hre⟩, ⟨w.im, him⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast, mul_zero, zero_mul, add_zero]
      exact ha
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast, mul_zero, zero_mul, add_zero]
      exact hb

private lemma intCast_eq_natAbs_or (n : ℤ) :
    ((n : ℤ) : Q21) = ((n.natAbs : ℕ) : Q21) ∨ ((n : ℤ) : Q21) = -((n.natAbs : ℕ) : Q21) := by
  rcases Int.natAbs_eq n with h | h
  · left
    have h1 := congrArg (Int.cast (R := Q21)) h
    rwa [Int.cast_natCast] at h1
  · right
    have h1 := congrArg (Int.cast (R := Q21)) h
    rwa [Int.cast_neg, Int.cast_natCast] at h1

lemma dvd_natCast_qnorm_self (d : Q21) : d ∣ ((qnorm d : ℕ) : Q21) := by
  have h : d ∣ ((d.norm : ℤ) : Q21) := ⟨star d, (q21_mul_star d).symm⟩
  unfold qnorm
  rcases intCast_eq_natAbs_or d.norm with h1 | h1
  · rwa [h1] at h
  · rw [h1] at h; exact (dvd_neg).mp h

lemma exists_two_rep_primes_of_split {q : ℕ} (hq : Nat.Prime q)
    (hmod : Split21 q) :
    ∃ p1 p2 : Q21, p1 ≠ p2 ∧ IsRep p1 ∧ Prime p1 ∧ qnorm p1 = q ∧
      IsRep p2 ∧ Prime p2 ∧ qnorm p2 = q ∧ Associated (p1 * p2) (q : Q21) ∧
      ∀ p : Q21, IsRep p → Prime p → qnorm p = q → p = p1 ∨ p = p2 := by
  have hq2 : q ≠ 2 := by unfold Split21 at hmod; omega
  have hq21 : ¬ q ∣ 21 := by
    intro h
    unfold Split21 at hmod
    have hd : q ∣ 3*7 := h
    rcases hq.dvd_or_dvd hd with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h; omega
  have hqpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have : Fact q.Prime := ⟨hq⟩
  have hsq_q := isSquare_twentyone_zmod_of_split hq hmod
  rcases hsq_q with ⟨r0, hr0⟩
  set t0 : ℤ := (r0.val : ℤ)
  set t : ℤ := if t0 % 2 = 0 then t0 + (q : ℤ) else t0
  have ht_odd : t % 2 = 1 := by
    have hqodd : (q : ℤ) % 2 = 1 := by
      have := hq.eq_two_or_odd.resolve_left hq2; omega
    dsimp [t]; split_ifs <;> omega
  set a : ℤ := (t - 1) / 2
  have h2a1 : 2 * a + 1 = t := by dsimp [a]; omega
  have ht_sq : (q : ℤ) ∣ t ^ 2 - 21 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have ht_eq : (t : ZMod q) = r0 := by
      dsimp [t, t0]; split_ifs
      · simp
      · simp
    rw [ht_eq, sq, ← hr0, sub_self]
  have ha_norm : (q : ℤ) ∣ (⟨a, 1⟩ : Q21).norm := by
    have h4 : 4 * (⟨a, 1⟩ : Q21).norm = t ^ 2 - 21 := by
      rw [QuadraticAlgebra.norm_def, ← h2a1]; ring
    have hq4 : (q : ℤ) ∣ 4 * (⟨a, 1⟩ : Q21).norm := h4 ▸ ht_sq
    have hqpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hqpZ.dvd_or_dvd hq4 with hq4' | hok
    · exfalso
      have : q ∣ 4 := Int.ofNat_dvd.mp hq4'
      have ht : q ∣ 2 * 2 := this
      have hd2 : q ∣ 2 := (hq.dvd_or_dvd ht).elim id id
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)
    · exact hok

  have hq_not_prime : ¬ Prime (q : Q21) := by
    intro hqp
    have hdvd : (q : Q21) ∣ (⟨a, 1⟩ : Q21) * star ⟨a, 1⟩ := by
      rw [q21_mul_star]
      rcases ha_norm with ⟨k, hk⟩
      exact ⟨(k : Q21), by exact_mod_cast hk⟩
    rcases hqp.dvd_or_dvd hdvd with h1 | h2
    · rcases (natCast_dvd_iff'.mp h1).2 with ⟨k, hk⟩
      simp at hk
      have : q ∣ 1 := Int.ofNat_dvd.mp ⟨k, hk⟩
      exact hq.ne_one (Nat.dvd_one.mp this)
    · rcases (natCast_dvd_iff'.mp h2).2 with ⟨k, hk⟩
      simp at hk
      have : (q : ℤ) ∣ 1 := ⟨-k, by linarith⟩
      exact hq.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp this))
  have hq_ne0 : (q : Q21) ≠ 0 := by
    intro h; have := congrArg qnorm h; rw [qnorm_natCast, qnorm_zero] at this; nlinarith [hq.pos]
  have hq_nu : ¬ IsUnit (q : Q21) := by
    rw [← qnorm_eq_one_iff, qnorm_natCast]; nlinarith [hq.two_le]
  obtain ⟨p0, hp0_irr, hp0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hq_nu hq_ne0
  have hp0 : Prime p0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp0_irr
  set p1 : Q21 := toRep p0
  have hp1_prim : IsRep p1 := toRep_isRep hp0.ne_zero
  have hp1 : Prime p1 := (toRep_associated p0).prime_iff.mpr hp0
  have hp1_dvd : p1 ∣ (q : Q21) := (toRep_associated p0).dvd_iff_dvd_left.mpr hp0_dvd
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
      have hass : Associated p1 (q : Q21) := ⟨((qnorm_eq_one_iff c).mp hc1).unit, by
        rw [IsUnit.unit_spec, hc]⟩
      exact hq_not_prime (hass.prime_iff.mp hp1)
  set p2 : Q21 := toRep (star p1)
  have hstar_ne0 : star p1 ≠ 0 := fun h0 => hp1.ne_zero (by
    have := congrArg star h0; simpa using this)
  have hp2_prim : IsRep p2 := toRep_isRep hstar_ne0
  have hp2_norm : qnorm p2 = q := by
    rw [qnorm_toRep, ← hp1_norm]; unfold qnorm; rw [QuadraticAlgebra.norm_star]
  have hp2 : Prime p2 := prime_of_prime_qnorm (hp2_norm ▸ hq)
  have hass_mul : Associated (p1 * p2) (q : Q21) := by
    have h1 : Associated (p1 * p2) (p1 * star p1) :=
      (Associated.refl p1).mul_mul (toRep_associated (star p1))
    rw [q21_mul_star] at h1
    have h2 : Associated ((p1.norm : ℤ) : Q21) (q : Q21) := by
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

    have hsub_eq : p1 - star p1 = (⟨-p1.im, 2 * p1.im⟩ : Q21) := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_star]; ring
      · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_star]; ring
    have hq_norm : (q : ℤ) ∣ p1.norm := by
      rw [Int.natCast_dvd]; exact dvd_of_eq hp1_norm.symm
    have hq_21 : (q : ℤ) ∣ 21 * p1.im ^ 2 := by
      have h := qnorm_dvd_of_dvd (hsub_eq ▸ hp1_sub)
      rw [hp1_norm] at h
      have h' : (q : ℤ) ∣ (⟨-p1.im, 2 * p1.im⟩ : Q21).norm := Int.natCast_dvd.mpr h
      have hn : (⟨-p1.im, 2 * p1.im⟩ : Q21).norm = -(21 * p1.im ^ 2) := by
        rw [q21_norm_def]; ring
      rw [hn] at h'
      exact (dvd_neg).mp h'
    have hq_imZ : (q : ℤ) ∣ p1.im := by
      rcases hqpZ.dvd_or_dvd hq_21 with h21 | him2
      · exact (hq21 (Int.ofNat_dvd.mp h21)).elim
      · exact hqpZ.dvd_of_dvd_pow him2
    have hq_reZ : (q : ℤ) ∣ p1.re := by
      have h1 : (q : ℤ) ∣ p1.re ^ 2 := by
        have h2 : p1.re ^ 2 = p1.norm + p1.im * (5 * p1.im - p1.re) := by rw [q21_norm_def]; ring
        rw [h2]
        exact dvd_add hq_norm (dvd_mul_of_dvd_left hq_imZ _)
      exact hqpZ.dvd_of_dvd_pow h1
    have hqdvd_p1 : (q : Q21) ∣ p1 := natCast_dvd_iff'.mpr ⟨hq_reZ, hq_imZ⟩
    have hq2_le : q ^ 2 ≤ q := by
      have hle := qnorm_le_of_dvd hp1.ne_zero hqdvd_p1
      rwa [qnorm_natCast, hp1_norm] at hle
    nlinarith [hq.two_le]
  refine ⟨p1, p2, hne12, hp1_prim, hp1, hp1_norm, hp2_prim, hp2, hp2_norm, hass_mul, ?_⟩
  intro p hp_prim hp hpn
  have hp_dvd_q : p ∣ (q : Q21) := by
    have h1 : p ∣ ((qnorm p : ℕ) : Q21) := dvd_natCast_qnorm_self p
    rwa [hpn] at h1
  have hp_dvd_mul : p ∣ p1 * p2 := hass_mul.dvd_iff_dvd_right.mpr hp_dvd_q
  rcases hp.dvd_or_dvd hp_dvd_mul with h1 | h2
  · left
    rw [← toRep_eq_of_isRep hp_prim, ← toRep_eq_of_isRep hp1_prim, toRep_eq_iff_associated]
    exact associated_of_prime_dvd_prime hp hp1 h1
  · right
    rw [← toRep_eq_of_isRep hp_prim, ← toRep_eq_of_isRep hp2_prim, toRep_eq_iff_associated]
    exact associated_of_prime_dvd_prime hp hp2 h2

lemma exists_nat_prime_dvd_of_prime {p : Q21} (hp2 : Prime p) :
    ∃ q : ℕ, Nat.Prime q ∧ p ∣ (q : Q21) := by
  have h2 : 2 ≤ qnorm p := two_le_qnorm_of_prime hp2
  suffices h : ∀ n : ℕ, 1 ≤ n → p ∣ (n : Q21) → ∃ q : ℕ, Nat.Prime q ∧ p ∣ (q : Q21) from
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
    have hdvd' : p ∣ (q : Q21) * (m : Q21) := by rw [← Nat.cast_mul, ← hm]; exact hdvd
    rcases hp2.dvd_or_dvd hdvd' with h1 | h2
    · exact ⟨q, hq, h1⟩
    · have hm_lt : m < n := by
        have := hq.two_le; nlinarith
      exact ih m hm_lt hm_pos h2

lemma repPrime_dichotomy {p : Q21} (hp1 : IsRep p) (hp2 : Prime p) :
    p = pi7 ∨ p = pi3 ∨
    (Nat.Prime (qnorm p) ∧ (Split21 (qnorm p))) ∨
    (∃ q : ℕ, Nat.Prime q ∧ (Inert21 q) ∧ p = (q : Q21)) := by
  rcases exists_nat_prime_dvd_of_prime hp2 with ⟨q, hq, hpq⟩
  by_cases hq7 : q = 7
  · subst hq7
    left
    have hpq' : p ∣ (7 : Q21) := by exact_mod_cast hpq
    have hp_dvd : p ∣ pi7 ^ 2 := associated_pi7_sq_seven.dvd_iff_dvd_right.mpr hpq'
    have hass := associated_of_prime_dvd_prime hp2 prime_pi7 (hp2.dvd_of_dvd_pow hp_dvd)
    rw [← toRep_eq_of_isRep hp1, ← toRep_eq_of_isRep isRep_pi7, toRep_eq_iff_associated]
    exact hass
  by_cases hq3 : q = 3
  · subst hq3
    right; left
    have hpq' : p ∣ (3 : Q21) := by exact_mod_cast hpq
    have hp_dvd : p ∣ pi3 ^ 2 := associated_pi3_sq_three.dvd_iff_dvd_right.mpr hpq'
    have hass := associated_of_prime_dvd_prime hp2 prime_pi3 (hp2.dvd_of_dvd_pow hp_dvd)
    rw [← toRep_eq_of_isRep hp1, ← toRep_eq_of_isRep isRep_pi3, toRep_eq_iff_associated]
    exact hass
  have hmod_cases := prime_mod_twentyone_cases hq hq7 hq3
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
    have hqp : Prime (q : Q21) := prime_natCast_of_inert hq hinert
    have hass := associated_of_prime_dvd_prime hp2 hqp hpq
    refine ⟨q, hq, hinert, ?_⟩
    rw [← toRep_eq_of_isRep hp1, ← toRep_eq_of_isRep (isRep_natCast hq.pos),
      toRep_eq_iff_associated]
    exact hass

end

end Q21Mitsui
