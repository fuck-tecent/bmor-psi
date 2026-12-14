import Conjectures.Goldbach.Hx1454MeanSquare.Part019
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.AtomRemainder -/
section
open Finset

namespace HXMS19.Collision

theorem atom_remainder {ι : Type} [DecidableEq ι] (A : Finset ι) (w : ι → ℝ)
    {M T R : ℝ} (ha : A.card = 5) (hw : ∀ i ∈ A, 1 ≤ w i)
    (hm : 1 < M) (ht : 1 ≤ T) (hr : 1 ≤ R) (hp : (∏ i ∈ A, w i)*R = M)
    (hsmall : ∀ i ∈ A, (w i * R)^4 < M)
    (hpair : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → T^3 < w i * w j) :
    R^16 < M ∧ R^2 * T^15 < M^2 ∧ ∀ i ∈ A, T^12 * R < (w i)^3 * M := by
  have hA : A.Nonempty := card_pos.mp (by rw [ha]; decide)
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hT : 0 < T := zero_lt_one.trans_le ht
  constructor
  · have h : (∏ i ∈ A, (w i * R)^4) < ∏ _i ∈ A, M :=
      prod_lt_prod_of_nonempty₀
        (fun i hi => pow_pos (mul_pos (zero_lt_one.trans_le (hw i hi)) hR) 4) hsmall hA
    rw [prod_pow, prod_mul_distrib, prod_const, prod_const, ha] at h
    refine lt_of_mul_lt_mul_left ?_ (pow_nonneg (zero_le_one.trans hm.le) 4)
    calc
      M^4 * R^16 = ((∏ i ∈ A, w i) * R^5)^4 := by rw [← hp]; ring
      _ < M^5 := h
      _ = M^4 * M := pow_succ M 4
  
  have hrow : ∀ i ∈ A, T^12 < (w i)^3 * (∏ j ∈ A, w j) := by
    intro i hi
    have hc : (A.erase i).card = 4 := by rw [card_erase_of_mem hi, ha]
    have h : (∏ _j ∈ A.erase i, T^3) < ∏ j ∈ A.erase i, w i * w j :=
      prod_lt_prod_of_nonempty₀ (fun _ _ => pow_pos hT 3)
        (fun j hj => hpair i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
        (card_pos.mp (by rw [hc]; decide))
    rw [prod_const, prod_mul_distrib, prod_const, hc, ← pow_mul] at h
    rw [← mul_prod_erase A w hi, ← mul_assoc, ← pow_succ]
    exact h
  constructor
  · 
    have h : (∏ _i ∈ A, T^12) < ∏ i ∈ A, (w i)^3 * (∏ j ∈ A, w j) :=
      prod_lt_prod_of_nonempty₀ (fun _ _ => pow_pos hT 12) hrow hA
    rw [prod_const, prod_mul_distrib, prod_pow, prod_const, ha] at h
    have htotal : T^15 < (∏ j ∈ A, w j)^2 := by
      apply lt_of_pow_lt_pow_left₀ 4 (sq_nonneg _)
      calc
        (T^15)^4 = (T^12)^5 := by ring
        _ < (∏ j ∈ A, w j)^3 * (∏ j ∈ A, w j)^5 := h
        _ = ((∏ j ∈ A, w j)^2)^4 := by ring
    rw [← hp, mul_comm _ R, mul_pow]
    exact mul_lt_mul_of_pos_left htotal (pow_pos hR 2)
  · intro i hi
    rw [← hp, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (hrow i hi) hR

end HXMS19.Collision
end

/- Goldbach19.FiveCount -/
section
namespace HXMS19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

theorem residue_bounds (hx : 0 < X) (hd : 0 < δ) (hb : FiveBlock ψ X δ t J V P j s) :
    (residueMass s:ℝ)^16 < length s ∧
      (residueMass s:ℝ)^2 * (threshold X)^15 < (length s:ℝ)^2 ∧
      ∀ i ∈ bigAtoms s, (threshold X)^12 * (residueMass s:ℝ) <
        (width s i:ℝ)^3 * length s := by
  have hr : 1 ≤ (residueMass s:ℝ) := by
    unfold residueMass
    exact_mod_cast mass_pos s (bigAtoms s)ᶜ
  have he : (∏ i ∈ bigAtoms s, (width s i:ℝ)) * residueMass s = length s := by
    rw [real_mass,← Nat.cast_mul]
    exact congrArg (Nat.cast (R := ℝ)) (mass_split s _)
  exact atom_remainder (bigAtoms s) (fun i => (width s i:ℝ)) hb.number
    (fun i _ => by exact_mod_cast width_pos s i) (length_gt_one hx hd hb.narrow.flat.product)
      (threshold_bounds hx).1 hr he hb.small hb.pair

def FiveCount (ψ : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ t J V P j (s : Shape (4*X) j), FiveBlock ψ X δ t J V P j s →
      (J.card:ℝ) * V^4 ≤ K * (4*(X:ℝ)) * (X:ℝ)^(19/8 + δ)

theorem narrow_case_split (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P j (s : Shape (4*X) j),
      NarrowBlock ψ X δ t J V P j s →
      (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) ∨ FiveBlock ψ X δ t J V P j s := by
  obtain ⟨N,hN⟩ := gap_eventually hψ hm hd
  refine ⟨max 1 N,?_⟩
  intro X hX t J V P j s hb
  exact (hN X (by omega) t J V P j s hb.flat.product).imp_right
    (five_of_gap (by omega) hd hb)

theorem narrow_iff_five (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    NarrowCount ψ δ ↔ FiveCount ψ δ := by
  constructor
  · rintro ⟨K,hK,N,hN⟩
    exact ⟨K,hK,N,fun X hx t J V P j s hb => hN X hx t J V P j s hb.narrow⟩
  rintro ⟨K,hK,N,hN⟩
  obtain ⟨M,hM⟩ := narrow_case_split hψ hm hd
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),max N M,?_⟩
  intro X hx t J V P j s hb
  rcases hM X (by omega) t J V P j s hb with h|h
  · apply h.trans
    have hh : (X:ℝ) ≤ max 1 K * (4*(X:ℝ)) := by
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (le_max_left 1 K))
      linarith [Nat.cast_nonneg (α := ℝ) X]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  · apply (hN X (by omega) t J V P j s h).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 K)
      (by positivity)) (by positivity)

end HXMS19.Boxes
end

/- Goldbach19.PrimeScales -/
section
namespace HXMS19.PrimeCut

open Finset

theorem prime_scales {Y A D M L : ℝ} (hY : 2^48 ≤ Y) (ha : 0 < A) (had : A ≤ D)
    (hm : M < Y) (ham : A*D^4 ≤ M) (hyad : Y^(3/8 : ℝ) < A*D)
    (hdm : D^4 < M) (hl : 0 < L) (hml : M ≤ L^4) (hlm : L^4 < 16*M) :
    1 < L/D ∧ (L/D)^2 < A ∧ 2*A*(L/D)*D^2 < Y^(3/4 : ℝ) := by
  have hd : 0 < D := ha.trans_le had
  have hy : 0 < Y := lt_of_lt_of_le (by norm_num) hY
  have hL : L^4 < 16 * Y := hlm.trans (by gcongr)
  
  have hq : 16 * Y < (A * D)^3 := by
    apply lt_of_pow_lt_pow_left₀ 8 (by positivity)
    calc
      (16 * Y)^8 = (16 : ℝ)^8 * Y^8 := mul_pow _ _ _
      _ ≤ Y * Y^8 := mul_le_mul_of_nonneg_right
        ((by norm_num : (16 : ℝ)^8 ≤ 2^48).trans hY) (by positivity)
      _ = (Y^(3/8 : ℝ))^24 := by
        rw [← Real.rpow_mul_natCast hy.le, show (3/8 : ℝ) * (24 : ℕ) = (9 : ℕ) by
          norm_num, Real.rpow_natCast]
        ring
      _ < (A * D)^24 := pow_lt_pow_left₀ hyad (by positivity) (by norm_num)
      _ = ((A * D)^3)^8 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [one_lt_div hd]
    exact lt_of_pow_lt_pow_left₀ 4 hl.le (hdm.trans_le hml)
  · rw [div_pow, div_lt_iff₀ (by positivity)]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    calc
      (L^2)^2 = L^4 := by ring
      _ < (A*D)^3 := hL.trans hq
      _ = A * (A^2 * D^3) := by ring
      _ ≤ D * (A^2 * D^3) := mul_le_mul_of_nonneg_right had (by positivity)
      _ = (A * D^2)^2 := by ring
  · have h256 : 256 < A * D := by
      apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
      calc
        (256 : ℝ)^3 ≤ 16 * 2^48 := by norm_num
        _ ≤ 16 * Y := by gcongr
        _ < (A * D)^3 := hq
    have h5 : (A*D)^5 ≤ Y^2 := by
      calc
        (A*D)^5 = A^3 * (A^2 * D^5) := by ring
        _ ≤ D^3 * (A^2 * D^5) := by gcongr
        _ = (A * D^4)^2 := by ring
        _ ≤ Y^2 := pow_le_pow_left₀ (by positivity) (ham.trans hm.le) _
    apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
    calc
      (2*A*(L/D)*D^2)^4 = 16 * (A*D)^4 * L^4 := by
        field_simp
        ring
      _ < 16 * (A*D)^4 * (16*Y) := mul_lt_mul_of_pos_left hL (by positivity)
      _ = 256 * ((A*D)^4 * Y) := by ring
      _ ≤ A*D * ((A*D)^4 * Y) := mul_le_mul_of_nonneg_right h256.le (by positivity)
      _ = (A*D)^5 * Y := by ring
      _ ≤ Y^2 * Y := mul_le_mul_of_nonneg_right h5 hy.le
      _ = (Y^(3/4 : ℝ))^4 := by
        rw [← Real.rpow_mul_natCast hy.le, show (3/4 : ℝ) * (4 : ℕ) = (3 : ℕ) by
          norm_num, Real.rpow_natCast]
        ring

end HXMS19.PrimeCut
end

/- Goldbach19.PrimeThreshold -/
section
namespace HXMS19.PrimeCut

theorem dyadic_multiple {D M : ℕ} (hd : 0 < D) (hm : D^4 < M) :
    ∃ k : ℕ, M ≤ (2^k*D)^4 ∧ (2^k*D)^4 < 16*M := by
  have he : ∃ k : ℕ, M ≤ (2^k*D)^4 := by
    have h : M ≤ 2^M*D := (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ hd)
    exact ⟨M,h.trans (le_self_pow₀ (by positivity : 0 < 2^M*D) (by decide))⟩
  have hmin := Nat.find_spec he
  have hpos : 0 < Nat.find he := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,one_mul] at hmin
    exact hm.not_ge hmin
  have hp := lt_of_not_ge (Nat.find_min he (Nat.sub_lt hpos (by decide : 0 < 1)))
  refine ⟨_,hmin,?_⟩
  calc
    (2^(Nat.find he)*D)^4 = 16*(2^(Nat.find he-1)*D)^4 := by
      have h : 2^Nat.find he = (2:ℕ)^(Nat.find he-1) * 2 :=
        (congrArg (fun n => (2:ℕ)^n) (Nat.sub_add_cancel hpos).symm).trans (pow_succ _ _)
      rw [h]
      ring
    _ < 16*M := Nat.mul_lt_mul_of_pos_left hp (by decide)

theorem integer_scales {A D M : ℕ} {Y : ℝ} (hy : 2^48 ≤ Y)
    (ha : 0 < A) (had : A ≤ D) (hm : (M:ℝ) < Y) (hsize : A*D^4 ≤ M)
    (hpair : Y^(3/8:ℝ) < (A:ℝ)*D) (hsmall : D^4 < M) :
    ∃ k : ℕ, 1 < (2:ℕ)^k ∧ ((2:ℕ)^k)^2 < A ∧ M ≤ (2^k*D)^4 ∧
      2*(A:ℝ)*2^k*(D:ℝ)^2 < Y^(3/4:ℝ) := by
  have hd := ha.trans_le had
  obtain ⟨k,hk,hk'⟩ := dyadic_multiple hd hsmall
  have hd' : 0 < (D:ℝ) := by positivity
  have h := prime_scales (A:=A) (D:=D) (L:=(2:ℝ)^k*D) hy
    (by exact_mod_cast ha) (by exact_mod_cast had) hm (by exact_mod_cast hsize)
    hpair (by exact_mod_cast hsmall) (by positivity) (by exact_mod_cast hk) (by exact_mod_cast hk')
  rw [mul_div_cancel_right₀ _ hd'.ne'] at h
  exact ⟨k, by exact_mod_cast h.1, by exact_mod_cast h.2.1, hk, h.2.2⟩

end HXMS19.PrimeCut
end

/- Goldbach19.PrimeStop -/
section
namespace HXMS19.PrimeCut

def Stop (T : ℝ) (m d p t : ℕ) : Prop :=
  d*p*t = m ∧ 0 < d ∧ p.Prime ∧ 0 < t ∧
  (d:ℝ) < T ∧ T ≤ (d:ℝ)*p ∧
  (∀ q : ℕ, q.Prime → q ∣ d → q ≤ p) ∧
  (∀ q : ℕ, q.Prime → q ∣ t → p ≤ q)

private theorem first_or_dvd {T : ℝ} {a n d p t : ℕ} (ha : a.Prime)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ a * n → a ≤ q) (hs : Stop T (a*n) d p t) :
    (d = 1 ∧ p = a) ∨ a ∣ d := by
  by_cases had : a ∣ d
  · exact Or.inr had
  left
  obtain ⟨he, _, hp, _, _, _, hpre, hpost⟩ := hs
  have hap : a ≤ p := hmin p hp (he ▸ dvd_mul_of_dvd_left (dvd_mul_left p d) t)
  have ha' : a ∣ d * p * t := he.symm ▸ dvd_mul_right a n
  have hpa : p ≤ a := by
    rcases ha.dvd_mul.mp ha' with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq ha hp).mp ((ha.dvd_mul.mp h).resolve_left had)).ge
    · exact hpost a ha h
  refine ⟨?_, le_antisymm hpa hap⟩
  by_contra hd
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd
  have haq := hmin q hq (he ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqd p) t)
  have hqa := le_antisymm ((hpre q hq hqd).trans hpa) haq
  exact had (hqa ▸ hqd)

private theorem strip_iff {T : ℝ} {a n d p t : ℕ} (ha : a.Prime)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ a * n → a ≤ q) :
    Stop T (a*n) (a*d) p t ↔ Stop (T/a) n d p t := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha.pos
  unfold Stop
  rw [mul_assoc a d p, mul_assoc a (d*p) t, mul_right_inj' ha.ne_zero,
    Nat.cast_mul, mul_assoc (a : ℝ), lt_div_iff₀' ha', div_le_iff₀' ha']
  constructor
  · rintro ⟨he, hd, hp, ht, hlo, hhi, hpre, hpost⟩
    refine ⟨he, Nat.pos_of_ne_zero ?_, hp, ht, hlo, hhi, ?_, hpost⟩
    · rintro rfl
      simp at hd
    · exact fun q hq hqd => hpre q hq (dvd_mul_of_dvd_right hqd a)
  · rintro ⟨he, hd, hp, ht, hlo, hhi, hpre, hpost⟩
    refine ⟨he, Nat.mul_pos ha.pos hd, hp, ht, hlo, hhi, ?_, hpost⟩
    intro q hq hqd
    rcases hq.dvd_mul.mp hqd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq ha).mp h]
      apply hmin p hp
      rw [← he]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left p d) t) a
    · exact hpre q hq h

theorem exists_unique_stop {T : ℝ} {m : ℕ} (ht : 1 < T) (hm : T ≤ m) :
    ∃! z : ℕ × ℕ × ℕ, Stop T m z.1 z.2.1 z.2.2 := by
  induction m using Nat.strong_induction_on generalizing T with
  | ind m ih =>
    have hm1 : 1 < m := by exact_mod_cast ht.trans_le hm
    let a := m.minFac
    have ha : a.Prime := Nat.minFac_prime hm1.ne'
    obtain ⟨n, he⟩ : a ∣ m := Nat.minFac_dvd m
    have hn : 0 < n := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn] at he
      omega
    have hmin : ∀ q : ℕ, q.Prime → q ∣ a * n → a ≤ q := by
      intro q hq hq'
      rw [← he] at hq'
      exact Nat.minFac_le_of_dvd hq.two_le hq'
    rw [he] at hm ⊢
    rcases le_or_gt T (a : ℝ) with hTa | haT
    · refine ⟨(1, a, n), ?_, ?_⟩
      · refine ⟨by simp, by simp, ha, hn, by simpa using ht, by simpa using hTa, ?_, ?_⟩
        · intro q hq hq'
          exact (hq.ne_one (Nat.eq_one_of_dvd_one hq')).elim
        · exact fun q hq hq' => hmin q hq (dvd_mul_of_dvd_right hq' a)
      · rintro ⟨d, p, t⟩ (hs : Stop T (a*n) d p t)
        rcases first_or_dvd ha hmin hs with ⟨rfl, rfl⟩ | had
        · have htn : t = n := mul_left_cancel₀ ha.ne_zero (by simpa using hs.1)
          rw [htn]
        · have had' : (a : ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hs.2.1 had
          exact ((hs.2.2.2.2.1).not_ge (hTa.trans had')).elim
    · have ha' : 0 < (a : ℝ) := by exact_mod_cast ha.pos
      have hlt : n < m := he.symm ▸ lt_mul_of_one_lt_left hn ha.one_lt
      have hlo : 1 < T / a := (lt_div_iff₀' ha').mpr (by simpa using haT)
      have hhi : T / a ≤ n := (div_le_iff₀' ha').mpr (by simpa using hm)
      obtain ⟨⟨d, p, t⟩, hs, hu⟩ := ih n hlt hlo hhi
      refine ⟨(a*d, p, t), (strip_iff ha hmin).mpr hs, ?_⟩
      rintro ⟨e, q, u⟩ (hz : Stop T (a*n) e q u)
      rcases first_or_dvd ha hmin hz with ⟨rfl, rfl⟩ | ⟨f, rfl⟩
      · exact (haT.not_ge (by simpa using hz.2.2.2.2.2.1)).elim
      · exact congrArg (fun z : ℕ × ℕ × ℕ => (a*z.1, z.2))
          (hu (f, q, u) ((strip_iff ha hmin).mp hz))

end HXMS19.PrimeCut
end
