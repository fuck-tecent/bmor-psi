import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIAxisIntegral

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset
noncomputable section

def extraPrimes (a b q : ℕ) : Finset ℕ := (2 * a).primeFactors \ (b * q).primeFactors

def extraMod (a b q : ℕ) : ℕ := ∏ p ∈ extraPrimes a b q, p

lemma extraPrimes_prime {a b q p : ℕ} (hp : p ∈ extraPrimes a b q) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1

lemma extraMod_dvd (a b q : ℕ) : extraMod a b q ∣ 2 * a :=
  (prod_dvd_prod_of_subset _ _ _ sdiff_subset).trans (Nat.prod_primeFactors_dvd (2 * a))

lemma extraMod_pos (a b q : ℕ) : 0 < extraMod a b q :=
  prod_pos fun _ hp => (extraPrimes_prime hp).pos

lemma extraMod_le {a : ℕ} (ha : 0 < a) (b q : ℕ) : extraMod a b q ≤ 2 * a :=
  Nat.le_of_dvd (by omega) (extraMod_dvd a b q)

lemma extraMod_coprime_q {a b q : ℕ} (hb : 0 < b) (hq : 0 < q) : (extraMod a b q).Coprime q := by
  unfold extraMod
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hp' := extraPrimes_prime hp
  refine hp'.coprime_iff_not_dvd.mpr fun hd => ?_
  exact (mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr
    ⟨hp', dvd_mul_of_dvd_right hd b, (Nat.mul_pos hb hq).ne'⟩)

lemma extraMod_totient (a b q : ℕ) :
    (extraMod a b q).totient = ∏ p ∈ extraPrimes a b q, (p - 1) := by
  suffices ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) from
    this (extraPrimes a b q) fun _ hp => extraPrimes_prime hp
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert p s hps ih =>
    intro hpr
    have hp : p.Prime := hpr p (mem_insert_self p s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr => hpr r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hr' := hs r hr
      exact (Nat.coprime_primes hp hr').mpr (fun heq => hps (heq ▸ hr))
    rw [prod_insert hps, prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]

def extraDensity (a b q : ℕ) : ℝ := ((extraMod a b q).totient : ℝ) / (extraMod a b q : ℝ)

lemma extraDensity_eq_prod (a b q : ℕ) :
    extraDensity a b q = ∏ p ∈ extraPrimes a b q, (1 - 1 / (p : ℝ)) := by
  rw [extraDensity, extraMod_totient, extraMod, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hp' := extraPrimes_prime hp
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp'.pos
  rw [Nat.cast_sub hp'.pos, Nat.cast_one]
  field_simp

lemma extraDensity_pos (a b q : ℕ) : 0 < extraDensity a b q := by
  unfold extraDensity
  have hpos := extraMod_pos a b q
  have htot := Nat.totient_pos.mpr hpos
  positivity

lemma extraDensity_le_one (a b q : ℕ) : extraDensity a b q ≤ 1 := by
  unfold extraDensity
  have hpos : (0 : ℝ) < extraMod a b q := Nat.cast_pos.mpr (extraMod_pos a b q)
  rw [div_le_one hpos]
  exact_mod_cast Nat.totient_le (extraMod a b q)

lemma extraDensity_lower {a : ℕ} (ha : 0 < a) (b q : ℕ) :
    1 / (2 * (a : ℝ)) ≤ extraDensity a b q := by
  unfold extraDensity
  have hpos := extraMod_pos a b q
  have htot : (1 : ℝ) ≤ (extraMod a b q).totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hpos)
  have hle : (extraMod a b q : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast extraMod_le ha b q
  calc
    1 / (2 * (a : ℝ)) ≤ 1 / (extraMod a b q : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hpos) hle
    _ ≤ ((extraMod a b q).totient : ℝ) / (extraMod a b q : ℝ) :=
      div_le_div_of_nonneg_right htot (by positivity)

def extraCond (a b q : ℕ) (m : ℤ) : Prop :=
  ∀ p ∈ extraPrimes a b q, if p = 2 ∧ ¬ 2 ∣ a then (2 : ℤ) ∣ m else ¬ (p : ℤ) ∣ m

instance (a b q : ℕ) (m : ℤ) : Decidable (extraCond a b q m) := by
  unfold extraCond
  infer_instance

lemma extraCond_mod {a b q : ℕ} {m₁ m₂ : ℤ}
    (h : Int.ModEq (extraMod a b q : ℤ) m₁ m₂) :
    extraCond a b q m₁ ↔ extraCond a b q m₂ := by
  unfold extraCond
  refine forall₂_congr fun p hp => ?_
  have hpm : (p : ℤ) ∣ (extraMod a b q : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem _ hp)
  have hmod : Int.ModEq (p : ℤ) m₁ m₂ := h.of_dvd hpm
  have hdvd : (p : ℤ) ∣ m₁ ↔ (p : ℤ) ∣ m₂ := by
    rw [← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
    exact ⟨fun h1 => hmod.symm.trans h1, fun h2 => hmod.trans h2⟩
  split_ifs with h2
  · simpa [h2.1] using hdvd
  · exact not_congr hdvd

def extraResidues (a b q v : ℕ) : Finset ℕ :=
  (range (extraMod a b q * q)).filter fun r => Nat.ModEq q r v ∧ extraCond a b q r

private lemma prime_set_residues_card (a : ℕ) (S : Finset ℕ) (hpr : ∀ p ∈ S, p.Prime) :
    ((range (∏ p ∈ S, p)).filter fun r : ℕ =>
      ∀ p ∈ S, if p = 2 ∧ ¬ 2 ∣ a then (2 : ℤ) ∣ (r : ℤ) else ¬ (p : ℤ) ∣ (r : ℤ)).card =
      ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hpr p (mem_insert_self p s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr => hpr r (mem_insert_of_mem hr)
    let M := ∏ r ∈ s, r
    have hMpos : 0 < M := prod_pos fun r hr => (hs r hr).pos
    have hcop : p.Coprime M := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      exact (Nat.coprime_primes hp (hs r hr)).mpr (fun heq => hps (heq ▸ hr))
    let P1 (r : ℕ) : Prop := if p = 2 ∧ ¬ 2 ∣ a then (2 : ℤ) ∣ (r : ℤ) else ¬ (p : ℤ) ∣ (r : ℤ)
    let P2 (r : ℕ) : Prop :=
      ∀ q ∈ s, if q = 2 ∧ ¬ 2 ∣ a then (2 : ℤ) ∣ (r : ℤ) else ¬ (q : ℤ) ∣ (r : ℤ)
    let A := (range p).filter P1
    let B := (range M).filter P2
    have hP1_mod {x y : ℕ} (h : Nat.ModEq p x y) : P1 x ↔ P1 y := by
      have hdvd : (p : ℤ) ∣ (x : ℤ) ↔ (p : ℤ) ∣ (y : ℤ) := by
        simp only [Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
        change x % p = y % p at h; rw [h]
      dsimp [P1]
      split_ifs with h2
      · simpa [h2.1] using hdvd
      · exact not_congr hdvd
    have hP2_mod {x y : ℕ} (h : Nat.ModEq M x y) : P2 x ↔ P2 y := by
      dsimp [P2]
      refine forall₂_congr fun q hq => ?_
      have hqm : q ∣ M := dvd_prod_of_mem _ hq
      have hqmod : Nat.ModEq q x y := h.of_dvd hqm
      have hdvd : (q : ℤ) ∣ (x : ℤ) ↔ (q : ℤ) ∣ (y : ℤ) := by
        simp only [Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
        change x % q = y % q at hqmod; rw [hqmod]
      split_ifs with h2
      · simpa [h2.1] using hdvd
      · exact not_congr hdvd
    have hA : A.card = p - 1 := by
      dsimp [A, P1]
      split_ifs with h2
      · obtain ⟨rfl, _⟩ := h2
        have hset : ((range 2).filter fun r : ℕ => (2 : ℤ) ∣ (r : ℤ)) = {0} := by
          ext r
          simp only [mem_filter, mem_range, mem_singleton]
          constructor
          · rintro ⟨hr, hd⟩; interval_cases r <;> omega
          · rintro rfl; exact ⟨by decide, by decide⟩
        rw [hset]; decide
      · have hset : ((range p).filter fun r : ℕ => ¬ (p : ℤ) ∣ (r : ℤ)) = (range p).erase 0 := by
          ext r
          simp only [mem_filter, mem_range, mem_erase, Int.natCast_dvd_natCast]
          constructor
          · rintro ⟨hr, hnd⟩
            exact ⟨fun h0 => hnd (h0 ▸ dvd_zero p), hr⟩
          · rintro ⟨hne, hr⟩
            exact ⟨hr, fun hd => hne (Nat.eq_zero_of_dvd_of_lt hd hr)⟩
        rw [hset, card_erase_of_mem (mem_range.mpr hp.pos), card_range]
    rw [prod_insert hps, prod_insert hps, ← hA, ← ih hs, ← card_product]
    refine card_bij (fun r _ => (r % p, r % M)) ?_ ?_ ?_
    · intro r hr
      obtain ⟨hr_lt, hcond⟩ := mem_filter.mp hr
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩,
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hMpos), ?_⟩⟩
      · exact (hP1_mod (Nat.mod_modEq r p)).mpr (hcond p (mem_insert_self p s))
      · exact (hP2_mod (Nat.mod_modEq r M)).mpr (fun q hq => hcond q (mem_insert_of_mem hq))
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := mem_range.mp (mem_filter.mp hr₁).1
      have h2 := mem_range.mp (mem_filter.mp hr₂).1
      simp only [Prod.mk.injEq] at heq
      exact ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heq.1, heq.2⟩).eq_of_lt_of_lt h1 h2
    · rintro ⟨u, w⟩ huw
      obtain ⟨hu, hw⟩ := mem_product.mp huw
      obtain ⟨hu_lt, hu_p⟩ := mem_filter.mp hu
      obtain ⟨hw_lt, hw_p⟩ := mem_filter.mp hw
      rw [mem_range] at hu_lt hw_lt
      let x := Nat.chineseRemainder hcop u w
      have hx_lt : x.val < p * M := Nat.chineseRemainder_lt_mul hcop u w hp.ne_zero hMpos.ne'
      have hxu : x.val % p = u := Eq.trans x.property.1 (Nat.mod_eq_of_lt hu_lt)
      have hxw : x.val % M = w := Eq.trans x.property.2 (Nat.mod_eq_of_lt hw_lt)
      refine ⟨x.val, mem_filter.mpr ⟨mem_range.mpr hx_lt, fun q hq => ?_⟩, Prod.ext hxu hxw⟩
      rcases mem_insert.mp hq with rfl | hqs
      · exact (hP1_mod x.property.1).mpr hu_p
      · exact (hP2_mod x.property.2).mpr hw_p q hqs

lemma extraResidues_card {a b q : ℕ} (hb : 0 < b) (hq : 0 < q) (v : ℕ) :
    (extraResidues a b q v).card = (extraMod a b q).totient := by
  let M := extraMod a b q
  have hMpos : 0 < M := extraMod_pos a b q
  have hcop : M.Coprime q := extraMod_coprime_q hb hq
  let B := (range M).filter fun r : ℕ => extraCond a b q (r : ℤ)
  have hB : B.card = M.totient := by
    rw [extraMod_totient]
    exact prime_set_residues_card a (extraPrimes a b q) (fun _ hp => extraPrimes_prime hp)
  rw [← hB]
  refine card_bij (fun r _ => r % M) ?_ ?_ ?_
  · intro r hr
    obtain ⟨_, _, hcond⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hMpos), ?_⟩
    exact (extraCond_mod (Int.natCast_modEq_iff.mpr (Nat.mod_modEq r M))).mpr hcond
  · intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨h1, hq1, _⟩ := mem_filter.mp hr₁
    obtain ⟨h2, hq2, _⟩ := mem_filter.mp hr₂
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨heq, hq1.trans hq2.symm⟩).eq_of_lt_of_lt (mem_range.mp h1) (mem_range.mp h2)
  · intro u hu
    obtain ⟨hu_lt, hu_cond⟩ := mem_filter.mp hu
    rw [mem_range] at hu_lt
    let x := Nat.chineseRemainder hcop u v
    have hx_lt : x.val < M * q := Nat.chineseRemainder_lt_mul hcop u v hMpos.ne' hq.ne'
    have hxu : x.val % M = u := Eq.trans x.property.1 (Nat.mod_eq_of_lt hu_lt)
    refine ⟨x.val, mem_filter.mpr ⟨mem_range.mpr hx_lt, x.property.2, ?_⟩, hxu⟩
    exact (extraCond_mod (Int.natCast_modEq_iff.mpr x.property.1)).mpr hu_cond

def typeIRow (a b q v : ℕ) (H : ℝ) : Finset ℤ :=
  (Icc (-(⌊H⌋₊ : ℤ)) (⌊H⌋₊ : ℤ)).filter fun m =>
    Int.ModEq q m v ∧ extraCond a b q m

lemma typeIRow_mem {a b q v : ℕ} {H : ℝ} (hH : 0 ≤ H) {m : ℤ} :
    m ∈ typeIRow a b q v H ↔ (m.natAbs : ℝ) ≤ H ∧ Int.ModEq q m v ∧ extraCond a b q m := by
  rw [typeIRow, mem_filter, mem_Icc, ← Nat.le_floor_iff hH]
  exact and_congr_left' (by omega)

lemma interval_residue_bound {d : ℕ} (hd : 1 ≤ d) (lo hi v : ℤ) (hlo : lo ≤ hi) :
    |(((Ioc lo hi).filter fun m => Int.ModEq d m v).card : ℝ) - ((hi : ℝ) - lo) / d| ≤ 1 := by
  let a' := ((lo : ℚ) - v) / d
  let b' := ((hi : ℚ) - v) / d
  have hle : a' ≤ b' := by unfold a' b'; gcongr
  have hc := Int.Ioc_filter_modEq_card lo hi (Int.natCast_pos.mpr hd) v
  change ((_ : ℕ) : ℤ) = max (⌊b'⌋ - ⌊a'⌋) 0 at hc
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hle))] at hc
  have hh : (((Ioc lo hi).filter fun m => Int.ModEq d m v).card : ℚ) =
      (⌊b'⌋ : ℚ) - (⌊a'⌋ : ℚ) := by exact_mod_cast hc
  have hb : |(((Ioc lo hi).filter fun m => Int.ModEq d m v).card : ℚ) - ((hi : ℚ) - lo) / d| ≤ 1 := by
    rw [hh, show ((hi : ℚ) - lo) / d = b' - a' by unfold a' b'; ring, abs_le]
    constructor <;> linarith only [Int.floor_le a', Int.floor_le b',
      Int.lt_floor_add_one a', Int.lt_floor_add_one b']
  exact_mod_cast hb

theorem typeIRow_bound {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : 1 ≤ q) (v : ℕ)
    {H : ℝ} (hH : 0 ≤ H) :
    |((typeIRow a b q v H).card : ℝ) - 2 * H * extraDensity a b q / (q : ℝ)| ≤ 4 * (a : ℝ) := by
  let M := extraMod a b q
  let d := M * q
  have hMpos : 0 < M := extraMod_pos a b q
  have hd : 1 ≤ d := Nat.mul_pos hMpos hq
  have hdr : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hdr' : 0 < (d : ℝ) := by linarith
  have hmaps : Set.MapsTo (fun m : ℤ => (m.emod (d : ℤ)).toNat)
      (typeIRow a b q v H) (extraResidues a b q v) := by
    intro m hm
    obtain ⟨_, hmq, hmcond⟩ := mem_filter.mp hm
    have h0 : 0 ≤ m.emod (d : ℤ) := Int.emod_nonneg m (by omega)
    have hlt : m.emod (d : ℤ) < d := Int.emod_lt_of_pos m (by omega)
    have hcast : (((m.emod (d : ℤ)).toNat : ℕ) : ℤ) = m.emod (d : ℤ) := Int.toNat_of_nonneg h0
    have hmod_d : Int.ModEq (d : ℤ) (((m.emod (d : ℤ)).toNat : ℕ) : ℤ) m := by
      rw [hcast]; exact Int.mod_modEq m (d : ℤ)
    refine mem_filter.mpr ⟨mem_range.mpr (show (m.emod (d : ℤ)).toNat < d by omega), ?_, ?_⟩
    · have hqmod : Int.ModEq (q : ℤ) (((m.emod (d : ℤ)).toNat : ℕ) : ℤ) (v : ℤ) :=
        (hmod_d.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left q M))).trans hmq
      exact Int.natCast_modEq_iff.mp hqmod
    · exact (extraCond_mod (hmod_d.of_dvd
        (Int.natCast_dvd_natCast.mpr (dvd_mul_right M q)))).mpr hmcond
  have hcard_eq : (typeIRow a b q v H).card =
      ∑ r ∈ extraResidues a b q v,
        ((Ioc (-(⌊H⌋₊ : ℤ) - 1) (⌊H⌋₊ : ℤ)).filter fun m => Int.ModEq (d : ℤ) m r).card := by
    rw [card_eq_sum_card_fiberwise hmaps]
    refine sum_congr rfl fun r hr => ?_
    congr 1
    ext m
    obtain ⟨hr_lt, hr_q, hr_cond⟩ := mem_filter.mp hr
    rw [mem_range] at hr_lt
    simp only [typeIRow, mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨hm_icc, _, _⟩, hrem⟩
      refine ⟨by omega, ?_⟩
      have h0 : 0 ≤ m.emod (d : ℤ) := Int.emod_nonneg m (by omega)
      have heq : m % (d : ℤ) = (r : ℤ) := by
        change m.emod (d : ℤ) = (r : ℤ)
        rw [← Int.toNat_of_nonneg h0, hrem]
      rw [Int.ModEq, heq, Int.emod_eq_of_lt (Int.natCast_nonneg r) (by exact_mod_cast hr_lt)]
    · rintro ⟨hm_ioc, hmod⟩
      have hmod_q : Int.ModEq (q : ℤ) m v :=
        (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left q M))).trans
          (Int.natCast_modEq_iff.mpr hr_q)
      have hcond : extraCond a b q m :=
        (extraCond_mod (hmod.of_dvd
          (Int.natCast_dvd_natCast.mpr (dvd_mul_right M q)))).mpr hr_cond
      have hrem : (m.emod (d : ℤ)).toNat = r := by
        have h1 : m % (d : ℤ) = (r : ℤ) := by
          rw [Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg r) (by exact_mod_cast hr_lt)] at hmod
          exact hmod
        change (m % (d : ℤ)).toNat = r
        rw [h1]; exact Int.toNat_natCast r
      exact ⟨⟨by omega, hmod_q, hcond⟩, hrem⟩
  have hmain : 2 * H * extraDensity a b q / (q : ℝ) =
      ∑ _r ∈ extraResidues a b q v, 2 * H / (d : ℝ) := by
    rw [sum_const, nsmul_eq_mul, extraResidues_card hb hq v, extraDensity]
    dsimp [d, M]
    have hM' : (0 : ℝ) < extraMod a b q := Nat.cast_pos.mpr hMpos
    have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    push_cast
    field_simp
  rw [hcard_eq, Nat.cast_sum, hmain, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ r ∈ extraResidues a b q v,
        |(((Ioc (-(⌊H⌋₊ : ℤ) - 1) (⌊H⌋₊ : ℤ)).filter fun m => Int.ModEq (d : ℤ) m r).card : ℝ) -
          2 * H / (d : ℝ)|
      ≤ ∑ _r ∈ extraResidues a b q v, (2 : ℝ) := by
        refine sum_le_sum fun r _ => ?_
        refine (abs_sub_le _ (((⌊H⌋₊ : ℤ) - (-(⌊H⌋₊ : ℤ) - 1) : ℤ) / (d : ℝ)) _).trans ?_
        have h1 := interval_residue_bound hd (-(⌊H⌋₊ : ℤ) - 1) (⌊H⌋₊ : ℤ) r (by omega)
        have h2 : |(((⌊H⌋₊ : ℤ) : ℝ) - ↑(-(⌊H⌋₊ : ℤ) - 1)) / (d : ℝ) - 2 * H / (d : ℝ)| ≤ 1 := by
          rw [← sub_div, abs_div, abs_of_nonneg hdr'.le, div_le_iff₀ hdr', abs_le]
          push_cast
          constructor <;> linarith [Nat.floor_le hH, Nat.lt_floor_add_one H]
        push_cast at h1 h2 ⊢
        linarith
    _ = ((extraResidues a b q v).card : ℝ) * 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 4 * (a : ℝ) := by
        rw [extraResidues_card hb hq v]
        have hle : ((extraMod a b q).totient : ℝ) ≤ 2 * (a : ℝ) := by
          exact_mod_cast (Nat.totient_le (extraMod a b q)).trans (extraMod_le ha b q)
        linarith

def typeILine (a b : ℕ) (X : ℝ) (q v n : ℕ) : Finset ℤ :=
  (typeIRow a b q v (arcHeight a b X n)).filter fun m => n.Coprime m.natAbs

theorem typeILine_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} (hx : 1 ≤ X)
    {q : ℕ} (hq : 1 ≤ q) (v : ℕ) {n : ℕ} (hp : n.Prime) (hn : X ^ (3 / 8 : ℝ) < (n : ℝ)) :
    |((typeILine a b X q v n).card : ℝ) -
      2 * arcHeight a b X n * extraDensity a b q / (q : ℝ)| ≤
        (4 * (a : ℝ) + 4) * X ^ (1 / 8 : ℝ) := by
  let S := typeIRow a b q v (arcHeight a b X n)
  let T := typeILine a b X q v n
  let M := ⌊X ^ (1 / 8 : ℝ)⌋₊
  let U := Icc (-(M : ℤ)) (M : ℤ)
  have hx0 : 0 < X := by linarith
  have hr := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hsub : S \ T ⊆ U.image (fun m => (n : ℤ) * m) := by
    intro m hm
    obtain ⟨hm, hnot⟩ := mem_sdiff.mp hm
    have hd : n ∣ m.natAbs := by
      by_contra h
      exact hnot (mem_filter.mpr ⟨hm, hp.coprime_iff_not_dvd.mpr h⟩)
    have hbound := ((typeIRow_mem (arcHeight_bounds hb X n).1).mp hm).1.trans
      (arcHeight_le_sqrt hb hx0.le n)
    obtain ⟨k, rfl⟩ := Int.natCast_dvd.mpr hd
    refine mem_image.mpr ⟨k, mem_Icc.mpr ?_, rfl⟩
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul] at hbound
    have hless : (k.natAbs : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp.pos : (0 : ℝ) < n)
      refine hbound.trans ?_
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 3 / 8 + 1 / 8 by norm_num, Real.rpow_add hx0]
      gcongr
    have : k.natAbs ≤ M := Nat.le_floor hless
    omega
  have hcard : ((S \ T).card : ℝ) ≤ 2 * X ^ (1 / 8 : ℝ) + 1 := by
    refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans ?_
    have he : U.card = 2 * M + 1 := by rw [Int.card_Icc]; omega
    rw [he]; push_cast
    gcongr
    exact Nat.floor_le (by positivity)
  have hd : |(T.card : ℝ) - S.card| = ((S \ T).card : ℝ) := by
    have ht : T ⊆ S := filter_subset _ _
    rw [abs_sub_comm, card_sdiff_of_subset ht, Nat.cast_sub (card_le_card ht), abs_of_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card ht)))]
  refine (abs_sub_le _ (S.card : ℝ) _).trans ((add_le_add (hd.le.trans hcard)
    (typeIRow_bound ha hb hq v (arcHeight_bounds hb X n).1)).trans ?_)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  nlinarith

def typeIConic (a b q c : ℕ) : Finset (ℕ × ℕ) := (range q ×ˢ range q).filter fun z =>
  z.1.Coprime q ∧ form a b z.1 z.2 % q = c % q

def typeICode (q : ℕ) (z : ℕ × ℤ) : ℕ × ℕ := (z.1 % q, (z.2 : ZMod q).val)

lemma typeICode_norm {a b q : ℕ} [NeZero q] (z : ℕ × ℤ) :
    form a b (typeICode q z).1 (typeICode q z).2 % q = normSq a b z % q := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [cast_normSq, typeICode, form, ZMod.natCast_mod]

lemma typeICode_eq {q : ℕ} [NeZero q] {z : ℕ × ℤ} {r : ℕ × ℕ} (hr : r.2 < q) :
    typeICode q z = r ↔ z.1 % q = r.1 ∧ Int.ModEq q z.2 r.2 := by
  rw [typeICode, Prod.ext_iff, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
  exact and_congr_right' ⟨fun he => by rw [← he, ZMod.natCast_zmod_val],
    fun he => by simp [he, ZMod.val_natCast_of_lt hr]⟩

lemma primitiveCode {a b : ℕ} {X : ℝ} {q c : ℕ} (hq : 1 ≤ q) (hq' : (q : ℝ) ≤ X ^ (3 / 8 : ℝ))
    {z : ℕ × ℤ} (hz : z ∈ primitivePairs a b X q c) : typeICode q z ∈ typeIConic a b q c := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hz, _, _, _⟩ := mem_filter.mp hz
  obtain ⟨hz, hp, hn⟩ := mem_filter.mp hz
  have hlt : q < z.1 := Nat.cast_lt.mp (hq'.trans_lt hn)
  have hcop := hp.coprime_iff_not_dvd.mpr (fun hd => hlt.not_ge (Nat.le_of_dvd hq hd))
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
    mem_range.mpr (ZMod.val_lt _)⟩, ?_, (typeICode_norm z).trans (mem_pairs.mp hz).2.2.2.2.2⟩
  exact (Nat.mod_modEq z.1 q).gcd_eq.trans hcop

lemma normSq_le_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} (hx : 0 ≤ X) (n : ℕ) (m : ℤ) :
    normSq a b (n, m) ≤ ⌊X⌋₊ ↔
      (n : ℝ) ≤ Real.sqrt (X / (a : ℝ)) ∧ (m.natAbs : ℝ) ≤ arcHeight a b X n := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [normSq_eq, Nat.le_floor_iff hx, Real.le_sqrt (by positivity) (div_nonneg hx ha'.le),
    le_div_iff₀ ha']
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  constructor
  · intro h
    have hn : (n : ℝ) ^ 2 * (a : ℝ) ≤ X := by nlinarith
    have hsub : 0 ≤ X - (a : ℝ) * (n : ℝ) ^ 2 := by linarith
    refine ⟨hn, (Real.le_sqrt (by positivity) (div_nonneg hsub hb'.le)).mpr ?_⟩
    rw [le_div_iff₀ hb']
    linarith
  · rintro ⟨hn, hm⟩
    have hsub : 0 ≤ X - (a : ℝ) * (n : ℝ) ^ 2 := by linarith
    have hm' := (Real.le_sqrt (by positivity) (div_nonneg hsub hb'.le)).mp hm
    rw [le_div_iff₀ hb'] at hm'
    linarith

lemma coprime_two_ab_iff {a b q c n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 1 ≤ q) (hc : c.Coprime q) (hnp : n.Prime) (hn_gt : 2 * a * b < n) (m : ℤ)
    (hmod : Nat.ModEq q (normSq a b (n, m)) c) :
    (Odd (normSq a b (n, m)) ∧ (normSq a b (n, m)).Coprime (a * b)) ↔ extraCond a b q m := by
  have hiff : (Odd (normSq a b (n, m)) ∧ (normSq a b (n, m)).Coprime (a * b)) ↔
      (normSq a b (n, m)).Coprime (2 * a * b) := by
    rw [mul_assoc, ← Nat.coprime_two_right]
    exact (Nat.coprime_mul_iff_right).symm
  rw [hiff]
  have hcop_q : (normSq a b (n, m)).Coprime q := hmod.gcd_eq.trans hc
  have hodd_n : Odd n := hnp.odd_of_ne_two (by have : 2 ≤ 2 * a * b := by nlinarith
                                               omega)
  have hndvd_n (p : ℕ) (hp : p.Prime) (hpd : p ∣ 2 * a * b) : ¬ p ∣ n := fun hpn => by
    have hle : p ≤ 2 * a * b := Nat.le_of_dvd (by positivity) hpd
    have heq : p = n := (Nat.prime_dvd_prime_iff_eq hp hnp).mp hpn
    omega
  constructor
  · intro hcop p hp
    have hp' := extraPrimes_prime hp
    have hp2a : p ∣ 2 * a := Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hp).1
    have hp_nb : ¬ p ∣ b := fun hpb => (mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr
      ⟨hp', dvd_mul_of_dvd_left hpb q, (Nat.mul_pos hb hq).ne'⟩)
    have hp_ndvd : ¬ p ∣ normSq a b (n, m) :=
      hp'.coprime_iff_not_dvd.mp (hcop.of_dvd_right (dvd_mul_of_dvd_left hp2a b)).symm
    split_ifs with h2
    · obtain ⟨rfl, hna⟩ := h2
      have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := by omega
      have hn1 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
      rw [show (2 : ℤ) = (2 : ℕ) by rfl, Int.natCast_dvd, Nat.dvd_iff_mod_eq_zero]
      rw [normSq_eq, Nat.dvd_iff_mod_eq_zero] at hp_ndvd
      rcases Nat.mod_two_eq_zero_or_one m.natAbs with h0 | h1
      · exact h0
      · exfalso
        apply hp_ndvd
        rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod b, Nat.pow_mod, Nat.pow_mod m.natAbs,
          ha1, hb1, hn1, h1]
    · have hpa : p ∣ a := by
        rcases hp'.dvd_mul.mp hp2a with hp2 | hpa
        · have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp hp2
          by_contra hna
          exact h2 ⟨heq, heq ▸ hna⟩
        · exact hpa
      intro hpm
      apply hp_ndvd
      rw [normSq_eq]
      exact dvd_add (dvd_mul_of_dvd_left hpa _)
        (dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd.mp hpm) (by decide : 2 ≠ 0)) b)
  · intro hextra
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
    have hpN : p ∣ normSq a b (n, m) := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpM : p ∣ 2 * a * b := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpn_q : ¬ p ∣ q := fun hpq =>
      hp.ne_one (Nat.dvd_one.mp (hcop_q ▸ Nat.dvd_gcd hpN hpq))
    have hpn_b : ¬ p ∣ b := fun hpb => by
      have hp_na : ¬ p ∣ a := fun hpa => hp.ne_one (Nat.dvd_one.mp (hab ▸ Nat.dvd_gcd hpa hpb))
      have hp_nn : ¬ p ∣ n := hndvd_n p hp hpM
      rw [normSq_eq] at hpN
      have hpan : p ∣ a * n ^ 2 := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpb _)).mp hpN
      rcases hp.dvd_mul.mp hpan with hpa | hpn2
      · exact hp_na hpa
      · exact hp_nn (hp.dvd_of_dvd_pow hpn2)
    have hp2a : p ∣ 2 * a := (hp.dvd_mul.mp hpM).resolve_right hpn_b
    have hp_mem : p ∈ extraPrimes a b q := by
      rw [extraPrimes, mem_sdiff]
      refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hp2a, by omega⟩, fun hmem => ?_⟩
      rcases hp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hmem) with hpb | hpq
      · exact hpn_b hpb
      · exact hpn_q hpq
    have hcond := hextra p hp_mem
    split_ifs at hcond with h2
    · obtain ⟨rfl, hna⟩ := h2
      have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := by omega
      have hn1 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
      have hm0 : m.natAbs % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (Int.natCast_dvd.mp hcond)
      rw [normSq_eq, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.mul_mod b,
        Nat.pow_mod, Nat.pow_mod m.natAbs, ha1, hb1, hn1, hm0] at hpN
      omega
    · have hpa : p ∣ a := by
        rcases hp.dvd_mul.mp hp2a with hp2 | hpa
        · have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
          by_contra hna
          exact h2 ⟨heq, heq ▸ hna⟩
        · exact hpa
      rw [normSq_eq] at hpN
      have hbm : p ∣ b * m.natAbs ^ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpa _)).mp hpN
      have hm2 : p ∣ m.natAbs ^ 2 := (hp.dvd_mul.mp hbm).resolve_left hpn_b
      exact hcond (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hm2))

theorem primitiveCode_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X : ℝ} (hx : 0 ≤ X) (hx' : (2 * a * b : ℝ) ≤ X ^ (3 / 8 : ℝ))
    {q c : ℕ} (hq : 1 ≤ q) (hc : c.Coprime q) {r : ℕ × ℕ} (hr : r ∈ typeIConic a b q c)
    (n : ℕ) (m : ℤ) :
    (n, m) ∈ primitivePairs a b X q c ∧ typeICode q (n, m) = r ↔
      n ∈ typeIPrimes X (Real.sqrt (X / (a : ℝ))) q r.1 ∧ m ∈ typeILine a b X q r.2 n := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hr, _, hrc⟩ := mem_filter.mp hr
  have hv := mem_range.mp (mem_product.mp hr).2
  rw [typeIPrimes_mem (Real.sqrt_nonneg _), typeILine, mem_filter,
    typeIRow_mem (arcHeight_bounds hb X n).1]
  constructor
  · rintro ⟨hz, he⟩
    obtain ⟨hz, hcop, ho, hcop_ab⟩ := mem_filter.mp hz
    obtain ⟨hz, hp, hn⟩ := mem_filter.mp hz
    obtain ⟨h1, h2⟩ := (typeICode_eq hv).mp he
    have hmp := mem_pairs.mp hz
    obtain ⟨hn', hm⟩ := (normSq_le_iff ha hb hx n m).mp hmp.2.2.2.2.1
    have hn_gt : 2 * a * b < n := by
      have : ((2 * a * b : ℕ) : ℝ) < (n : ℝ) := by
        push_cast; exact hx'.trans_lt hn
      exact_mod_cast this
    have hextra := (coprime_two_ab_iff ha hb hab hq hc hp hn_gt m hmp.2.2.2.2.2).mp ⟨ho, hcop_ab⟩
    exact ⟨⟨hn', h1, hp, hn⟩, ⟨hm, h2, hextra⟩, hcop⟩
  · rintro ⟨⟨hn', h1, hp, hn⟩, ⟨hm, h2, hextra⟩, hcop⟩
    have he : typeICode q (n, m) = r := (typeICode_eq hv).mpr ⟨h1, h2⟩
    have hmod : Nat.ModEq q (normSq a b (n, m)) c := by
      unfold Nat.ModEq
      rw [← typeICode_norm, he, hrc]
    have hns_le : normSq a b (n, m) ≤ ⌊X⌋₊ := (normSq_le_iff ha hb hx n m).mpr ⟨hn', hm⟩
    have hn_le : n ≤ ⌊X⌋₊ := by
      have : n ≤ normSq a b (n, m) := by rw [normSq_eq]; nlinarith [hp.pos]
      exact this.trans hns_le
    have hm_le : m.natAbs ≤ ⌊X⌋₊ := by
      have : m.natAbs ≤ normSq a b (n, m) := by
        rw [normSq_eq]
        have hsq : m.natAbs ≤ m.natAbs ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
        nlinarith
      exact this.trans hns_le
    have hpair : (n, m) ∈ pairs a b X q c := mem_pairs.mpr
      ⟨hp.pos, hn_le, by omega, by omega, hns_le, hmod⟩
    have hn_gt : 2 * a * b < n := by
      have : ((2 * a * b : ℕ) : ℝ) < (n : ℝ) := by
        push_cast; exact hx'.trans_lt hn
      exact_mod_cast this
    obtain ⟨ho, hcop_ab⟩ := (coprime_two_ab_iff ha hb hab hq hc hp hn_gt m hmod).mpr hextra
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hpair, hp, hn⟩, hcop, ho, hcop_ab⟩, he⟩

theorem axisSum_fibers {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X : ℝ} (hx : 0 ≤ X) (hx' : (2 * a * b : ℝ) ≤ X ^ (3 / 8 : ℝ))
    {q c : ℕ} (hq : 1 ≤ q) (hq' : (q : ℝ) ≤ X ^ (3 / 8 : ℝ)) (hc : c.Coprime q) :
    axisSum a b X q c = ∑ r ∈ typeIConic a b q c,
      ∑ n ∈ typeIPrimes X (Real.sqrt (X / (a : ℝ))) q r.1,
        Real.log n * ((typeILine a b X q r.2 n).card : ℝ) := by
  rw [axisSum, ← sum_fiberwise_of_maps_to (fun _ hz => primitiveCode hq hq' hz)]
  refine sum_congr rfl fun r hr => ?_
  have he (z : ℕ × ℤ) := primitiveCode_iff ha hb hab hx hx' hq hc hr z.1 z.2
  rw [← sum_fiberwise_of_maps_to (fun z hz => ((he z).mp (mem_filter.mp hz)).1)]
  refine sum_congr rfl fun n hn => ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  symm
  refine sum_bij' (fun m _ => (n, m)) (fun z _ => z.2) ?_ ?_ ?_ ?_ ?_
  · exact fun m hm => mem_filter.mpr ⟨mem_filter.mpr ((he (n, m)).mpr ⟨hn, hm⟩), rfl⟩
  · intro z hz
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    rw [← h]; exact ((he z).mp (mem_filter.mp hz)).2
  · exact fun _ _ => rfl
  · exact fun z hz => Prod.ext (mem_filter.mp hz).2.symm rfl
  · exact fun _ _ => rfl

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
