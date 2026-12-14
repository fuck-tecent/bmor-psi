import Conjectures.Goldbach.Ogp12ErdosDistinct.EkBalance
import Conjectures.Goldbach.Ogp12ErdosDistinct.EkConic
import Conjectures.Goldbach.Ogp12ErdosDistinct.EkInterface

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_aux

open Finset Filter Topology
noncomputable section


def form (u v : ℕ) := 1 * u ^ 2 + 1 * v ^ 2

def normSq (z : ℕ × ℤ) := form z.1 z.2.natAbs

def roots (p : ℕ) : ℕ := ((range p).filter fun v => form 1 v % p = 0).card

def factor (p : ℕ) : ℝ := (1 - (roots p : ℝ) / p) / (1 - 1 / (p : ℝ))

def trunc (q N : ℕ) : ℝ := ∏ p ∈ (Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ q), factor p

def psi (q : ℕ) := limUnder atTop (trunc q)

def conic (q c : ℕ) := ((range q ×ˢ range q).filter fun z =>
  z.1.Coprime q ∧ form z.1 z.2 % q = c % q).card

def density (q c : ℕ) : ℝ := if c.Coprime q then psi q / (q.totient : ℝ) ^ 2 * conic q c else 0

def pairs (y : ℝ) (q c : ℕ) : Finset (ℕ × ℤ) :=
  (Icc 1 ⌊y⌋₊ ×ˢ Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)).filter fun z =>
    normSq z ≤ ⌊y⌋₊ ∧ normSq z % q = c % q

def tau (q : ℕ) : ℝ := q.divisors.card

lemma one_le_tau {q : ℕ} (hq : 1 ≤ q) : 1 ≤ tau q := by
  exact Nat.one_le_cast.mpr (card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩)


def signedRecip (p : ℕ) : ℝ := if p.Prime then (ZMod.χ₄ p : ℝ) / p else 0

theorem signedRecip_limit : ∃ b : ℝ, Tendsto (fun N => ∑ n ∈ range (N + 1), signedRecip n)
    atTop (𝓝 b) := by
  let z (n : ℕ) : ℝ := if n.Prime then (chiFour n : ℝ) * Real.log n / n else 0
  let f (n : ℕ) := (Real.log (max (n : ℝ) 2))⁻¹
  have hanti : Antitone f := by
    intro m n hmn
    apply inv_anti₀ (Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _)))
    apply Real.log_le_log (by positivity)
    gcongr
  have ht : Tendsto f atTop (𝓝 0) := by
    refine (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp [f, max_eq_left (show (2 : ℝ) ≤ n by exact_mod_cast hn)]
  let B := (2 + 16 * (Real.log 4 + 4)) / chiFourModelConstant + WeightedTorusJets.Mertens.E₁
  have hB : ∀ n, ‖∑ i ∈ range n, z i‖ ≤ |B| := by
    intro n
    rcases n with _ | _ | n
    · simp
    · simp [z]
    rw [Real.norm_eq_abs, show (∑ i ∈ range (n + 2), z i) = ∑ p ∈ (n+1).primesLE,
        (chiFour p : ℝ) * Real.log p / p by rw [Nat.primesLE_eq_filter_range, sum_filter]]
    exact (chiFour_mertens_prime_log_bound _ (by omega)).trans (le_abs_self _)
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete
    (hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded ht hB)
  refine ⟨b, (hb.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun n => ?_)⟩
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hl := Real.log_pos (show (1 : ℝ) < p by linarith)
    simp only [f, z, signedRecip, hp, ite_true, smul_eq_mul, max_eq_left hp2]
    change _ * ((ZMod.χ₄ p : ℝ) * _ / _) = _
    field_simp
  · simp [signedRecip,z,hp]

theorem roots_eq {p : ℕ} (hp : p.Prime) : (roots p : ℤ) = ZMod.χ₄ p + 1 := by
  by_cases ht : p = 2
  · subst p
    rw [show roots 2 = 1 by decide, ZMod.χ₄_nat_eq_if_mod_four]
    norm_num
  have : Fact p.Prime := ⟨hp⟩
  have he (v : ℕ) : form 1 v % p = 0 ↔ (1 : ZMod p) * (v : ZMod p) ^ 2 = -1 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    simp only [form, Nat.cast_add, Nat.cast_one, Nat.cast_pow, one_pow, one_mul]
    rw [add_comm, ← eq_neg_iff_add_eq_zero]
  rw [roots, ← sum_boole, ← legendreSym.at_neg_one ht]
  simp_rw [he]
  rw [FiDiag.rangeZ (fun v : ZMod p => if 1 * v ^ 2 = -1 then (1 : ℤ) else 0),
    FiDiag.sqCount (lt_of_le_of_ne hp.two_le (Ne.symm ht)) _ _ one_ne_zero]
  simp [legendreSym]

theorem factor_eq {p : ℕ} (hp : p.Prime) :
    factor p = 1 - (ZMod.χ₄ p : ℝ) / (p - 1 : ℝ) := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr : (roots p : ℝ) = (ZMod.χ₄ p : ℝ) + 1 := by exact_mod_cast roots_eq hp
  rw [factor, hr]
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  field_simp
  ring

theorem factor_lower {p : ℕ} (hp : p.Prime) : 1 / 2 ≤ factor p := by
  rw [factor_eq hp, ZMod.χ₄_nat_eq_if_mod_four]
  by_cases ht : p = 2
  · subst p; norm_num
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hd : 0 < (p : ℝ) - 1 := by linarith
  split_ifs <;> push_cast <;> field_simp <;> linarith

theorem factor_pos {p : ℕ} (hp : p.Prime) : 0 < factor p :=
  lt_of_lt_of_le (by norm_num) (factor_lower hp)

def logFactor (n : ℕ) : ℝ := if n.Prime then Real.log (factor n) else 0

lemma factor_remainder {p : ℕ} (hp : 4 ≤ p) :
    |logFactor p + signedRecip p| ≤ 4 * (1 / (p : ℝ) ^ 2) := by
  by_cases h : p.Prime
  · have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
    have h₀ : (0 : ℝ) < p := by linarith
    have h₁ : 0 < (p : ℝ) - 1 := by linarith
    have h₂ : 0 < (p : ℝ) - 2 := by linarith
    rw [logFactor, signedRecip, ite_eq_left h, ite_eq_left h, abs_le]
    constructor
    · refine le_trans ?_ (add_le_add_left (Real.one_sub_inv_le_log_of_pos (factor_pos h)) _)
      rw [factor_eq h, ZMod.χ₄_nat_eq_if_mod_four]
      split_ifs <;> push_cast
      · simp
      · rw [show 1 - 1 / ((p : ℝ) - 1) = (p - 2 : ℝ) / (p - 1) by field_simp; ring]
        field_simp
        nlinarith
      · rw [show 1 - -1 / ((p : ℝ) - 1) = (p : ℝ) / (p - 1) by field_simp; ring]
        field_simp
        nlinarith
    · refine le_trans (add_le_add_left (Real.log_le_sub_one_of_pos (factor_pos h)) _) ?_
      rw [factor_eq h, ZMod.χ₄_nat_eq_if_mod_four]
      split_ifs <;> push_cast <;> field_simp <;> nlinarith
  · simp [logFactor, signedRecip, h]

theorem logFactor_limit : ∃ b : ℝ, Tendsto (fun N => ∑ n ∈ range (N + 1), logFactor n)
    atTop (𝓝 b) := by
  have hs : Summable (fun n => logFactor n + signedRecip n) := by
    refine ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 4
      ).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [Real.norm_eq_abs]
    exact factor_remainder hn
  obtain ⟨b, hb⟩ := signedRecip_limit
  have ht := hs.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨_, (ht.sub hb).congr' (Eventually.of_forall fun N => ?_)⟩
  simp only [Function.comp_apply, sum_add_distrib, add_sub_cancel_right]

lemma prime_range (N : ℕ) : (range (N + 1)).filter Nat.Prime =
    (Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ 1) := by
  ext p
  simp only [mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨hn, hp⟩
    exact ⟨⟨hp.two_le, by omega⟩, hp, fun h => hp.ne_one (Nat.dvd_one.mp h)⟩
  · rintro ⟨⟨_, hn⟩, hp, _⟩
    exact ⟨by omega, hp⟩

theorem psi_one : 0 < psi 1 ∧ Tendsto (trunc 1) atTop (𝓝 (psi 1)) := by
  obtain ⟨b, hb⟩ := logFactor_limit
  have ht : Tendsto (trunc 1) atTop (𝓝 (Real.exp b)) := by
    refine hb.rexp.congr' (Eventually.of_forall fun N => ?_)
    rw [Real.exp_sum, trunc, ← prime_range, prod_filter]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · simp [logFactor, hp, Real.exp_log (factor_pos hp)]
    · simp [logFactor, hp]
  rw [psi, ht.limUnder_eq]
  exact ⟨Real.exp_pos _, ht⟩

def deleted (q : ℕ) : ℝ := ∏ p ∈ q.primeFactors, factor p

lemma deleted_pos (q : ℕ) : 0 < deleted q :=
  prod_pos fun _ hp => factor_pos (Nat.prime_of_mem_primeFactors hp)

theorem trunc_mul_deleted {q N : ℕ} (hq : 1 ≤ q) (hN : q ≤ N) :
    trunc q N * deleted q = trunc 1 N := by
  let S := (range (N + 1)).filter Nat.Prime
  have hq' : S.filter (fun p => ¬ p ∣ q) = (Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ q) := by
    ext p
    simp only [S, mem_filter, mem_range, mem_Icc]
    exact ⟨fun ⟨⟨h, hp⟩, hn⟩ => ⟨⟨hp.two_le, by omega⟩, hp, hn⟩,
      fun ⟨⟨_, h⟩, hp, hn⟩ => ⟨⟨by omega, hp⟩, hn⟩⟩
  have hd : S.filter (fun p => p ∣ q) = q.primeFactors := by
    ext p
    simp only [S, mem_filter, mem_range, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨_, hp⟩, h⟩ => ⟨hp, h, by omega⟩,
      fun ⟨hp, h, _⟩ => ⟨⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hq h).trans hN), hp⟩, h⟩⟩
  rw [trunc, deleted, trunc, ← hq', ← hd, mul_comm, prod_filter_mul_prod_filter_not,
    ← prime_range]

theorem psi_formula {q : ℕ} (hq : 1 ≤ q) :
    psi q = psi 1 / deleted q ∧ Tendsto (trunc q) atTop (𝓝 (psi q)) := by
  have ht : Tendsto (trunc q) atTop (𝓝 (psi 1 / deleted q)) := by
    refine (psi_one.2.div_const (deleted q)).congr' ?_
    filter_upwards [eventually_ge_atTop q] with N hN
    exact (div_eq_iff (deleted_pos q).ne').mpr (trunc_mul_deleted hq hN).symm
  exact ⟨ht.limUnder_eq, tendsto_nhds_limUnder ⟨_, ht⟩⟩

theorem psi_pos {q : ℕ} (hq : 1 ≤ q) : 0 < psi q := by
  rw [(psi_formula hq).1]
  exact div_pos psi_one.1 (deleted_pos q)

theorem psi_le {q : ℕ} (hq : 1 ≤ q) : psi q ≤ psi 1 * tau q := by
  have h : 1 ≤ tau q * deleted q := by
    unfold deleted tau
    rw [Nat.card_divisors (by omega : q ≠ 0), Nat.cast_prod, ← prod_mul_distrib]
    refine one_le_prod₀ fun p hp => ?_
    obtain ⟨hp', hd, hn⟩ := Nat.mem_primeFactors.mp hp
    have ht : (2 : ℝ) ≤ (↑(q.factorization p + 1) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (hp'.factorization_pos_of_dvd hn hd)
    exact le_trans (by norm_num : (1 : ℝ) ≤ 2 * (1 / 2))
      (mul_le_mul ht (factor_lower hp') (by norm_num) (by positivity))
  rw [(psi_formula hq).1, div_le_iff₀ (deleted_pos q), mul_assoc]
  exact le_mul_of_one_le_right psi_one.1.le h

def solutions (q c : ℕ) := (range q ×ˢ range q).filter fun z =>
  z.1.Coprime q ∧ form z.1 z.2 % q = c % q

lemma mem_solutions {q c : ℕ} {z : ℕ × ℕ} : z ∈ solutions q c ↔
    (z.1 < q ∧ z.2 < q) ∧ z.1.Coprime q ∧ Nat.ModEq q (form z.1 z.2) c := by
  simp only [solutions, mem_filter, mem_product, mem_range, Nat.ModEq]

def residue (q : ℕ) (z : ℕ × ℕ) := (z.1 % q, z.2 % q)

lemma mem_residue {q c : ℕ} (hq : 0 < q) (z : ℕ × ℕ) :
    residue q z ∈ solutions q c ↔ z.1.Coprime q ∧ Nat.ModEq q (form z.1 z.2) c := by
  have hx : Nat.ModEq q (z.1 % q) z.1 := Nat.mod_mod _ _
  have hy : Nat.ModEq q (z.2 % q) z.2 := Nat.mod_mod _ _
  have he : Nat.ModEq q (form (z.1 % q) (z.2 % q)) (form z.1 z.2) := by
    simpa only [form, one_mul] using (hx.pow 2).add (hy.pow 2)
  simp only [mem_solutions, residue, Nat.mod_lt _ hq, true_and, Nat.Coprime, hx.gcd_eq]
  exact and_congr_right fun _ => ⟨he.symm.trans, he.trans⟩

theorem conic_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (c : ℕ) :
    conic (a * b) c = conic a c * conic b c := by
  change (solutions (a * b) c).card = (solutions a c).card * (solutions b c).card
  rw [← card_product]
  have hmem (z : ℕ × ℕ) (hz : z.1 < a * b ∧ z.2 < a * b) :
      (residue a z, residue b z) ∈ solutions a c ×ˢ solutions b c ↔ z ∈ solutions (a*b) c := by
    rw [mem_product, mem_residue ha, mem_residue hb, mem_solutions, and_iff_right hz,
      Nat.coprime_mul_iff_right, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact and_and_and_comm
  refine card_bij (fun z _ => (residue a z, residue b z))
    (fun z hz => (hmem z (mem_solutions.mp hz).1).mpr hz) ?_ ?_
  · intro z hz w hw he
    obtain ⟨⟨hz₁, hz₂⟩, _⟩ := mem_solutions.mp hz
    obtain ⟨⟨hw₁, hw₂⟩, _⟩ := mem_solutions.mp hw
    simp only [residue, Prod.mk.injEq] at he
    exact Prod.ext (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨he.1.1, he.2.1⟩).eq_of_lt_of_lt hz₁ hw₁)
      (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨he.1.2, he.2.2⟩).eq_of_lt_of_lt hz₂ hw₂)
  · rintro ⟨u, v⟩ huv
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    obtain ⟨⟨hu₁, hu₂⟩, _⟩ := mem_solutions.mp hu
    obtain ⟨⟨hv₁, hv₂⟩, _⟩ := mem_solutions.mp hv
    let x := Nat.chineseRemainder hc u.1 v.1
    let y := Nat.chineseRemainder hc u.2 v.2
    have he : (residue a (x.val, y.val), residue b (x.val, y.val)) = (u, v) := by
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · exact Eq.trans x.property.1 (Nat.mod_eq_of_lt hu₁)
      · exact Eq.trans y.property.1 (Nat.mod_eq_of_lt hu₂)
      · exact Eq.trans x.property.2 (Nat.mod_eq_of_lt hv₁)
      · exact Eq.trans y.property.2 (Nat.mod_eq_of_lt hv₂)
    refine ⟨(x.val, y.val), (hmem _ ⟨Nat.chineseRemainder_lt_mul hc _ _ ha.ne' hb.ne',
      Nat.chineseRemainder_lt_mul hc _ _ ha.ne' hb.ne'⟩).mp ?_, he⟩
    rwa [he]

theorem conic_eq_count (q c : ℕ) : conic q c = FiDiag.count 1 1 c q := by
  unfold conic FiDiag.count
  congr 1
  ext z
  have he : ((form z.1 z.2 : ℕ) : ℤ) = 1 * (z.1 : ℤ) ^ 2 + 1 * (z.2 : ℤ) ^ 2 := by
    simp [form]
  simp only [mem_filter, ← he, Int.natCast_modEq_iff, Nat.ModEq]

theorem conic_prime_power {p e c : ℕ} (hp : p.Prime) (he : 0 < e)
    (hc : c.Coprime (p ^ e)) : conic (p ^ e) c ≤ 2 * p ^ e := by
  have hcp := hc.of_dvd_right (dvd_pow_self p he.ne')
  rw [conic_eq_count]
  by_cases ht : p = 2
  · subst p
    have ho := (Int.odd_natCast c).mpr (Nat.coprime_two_right.mp hcp)
    have h₁ := (FiDiag.twoBase c ho).1
    have h₂ := FiDiag.binary c ho
    rcases eq_or_lt_of_le (show 1 ≤ e from he) with h | h
    · subst e; rw [pow_one]; change FiDiag.count 1 1 c 2 = 1 at h₁; omega
    · have hh := h₂ e h
      change FiDiag.count 1 1 c (2 ^ e) = _ at hh
      rw [hh]
      split <;> omega
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm ht)
  have hnd : ¬ (p : ℤ) ∣ (c : ℤ) := by exact_mod_cast hp.coprime_iff_not_dvd.mp hcp.symm
  have hnd1 : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast (show ¬ p ∣ 1 from fun h => hp.ne_one (Nat.dvd_one.mp h))
  have h := FiDiag.atPower hp2 1 1 c hnd e he
  rw [FiDiag.atPrime hp2 1 1 c (by decide) hnd] at h
  simp only [hnd1, ite_false] at h
  have hl (a : ℤ) : -1 ≤ legendreSym p a := by
    rw [legendreSym, quadraticChar_apply, quadraticCharFun]
    split_ifs <;> norm_num
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hr : (FiDiag.count 1 1 c (p ^ e) : ℤ) ≤ 2 * (p : ℤ) ^ e := by
    change (FiDiag.count 1 1 c (p ^ e) : ℤ) = _ at h
    rw [h, show (2 : ℤ) * p ^ e = (p : ℤ) ^ (e - 1) * (2 * p) by
      rw [← mul_assoc, mul_comm _ (2 : ℤ), mul_assoc, ← pow_succ, Nat.sub_add_cancel he]]
    exact mul_le_mul_of_nonneg_left (by linarith [hl (-4 * 1 * 1), hl (c * 1)]) (by positivity)
  exact_mod_cast hr

theorem conic_le {q c : ℕ} (hq : 1 ≤ q) (hc : c.Coprime q) : conic q c ≤ q.divisors.card * q := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (card_filter_le _ _).trans (by simp)
  | prime_pow p e hp he =>
    refine (conic_prime_power hp he hc).trans (Nat.mul_le_mul_right _ ?_)
    rw [Nat.divisors_prime_pow hp, card_map, card_range]
    omega
  | coprime a b ha hb hab ia ib =>
    obtain ⟨hca, hcb⟩ := Nat.coprime_mul_iff_right.mp hc
    rw [conic_mul (by omega) (by omega) hab, hab.card_divisors_mul, mul_mul_mul_comm]
    exact Nat.mul_le_mul (ia ha.le hca) (ib hb.le hcb)

lemma totient_bound {q : ℕ} (hq : 1 ≤ q) : (q : ℝ) ≤ tau q * q.totient := by
  have h : q ≤ q.divisors.card * q.totient := by
    calc
      q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _d ∈ q.divisors, q.totient := sum_le_sum fun _ hd =>
        Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by simp
  unfold tau
  exact_mod_cast h

theorem density_nonneg {q : ℕ} (hq : 1 ≤ q) (c : ℕ) : 0 ≤ density q c := by
  have := psi_pos hq
  rw [density]
  split <;> positivity

theorem density_le {q : ℕ} (hq : 1 ≤ q) (c : ℕ) : density q c ≤ psi 1 * tau q ^ 4 / q := by
  have hψ := psi_one.1
  have ht : 0 ≤ tau q := zero_le_one.trans (one_le_tau hq)
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [density]
  split
  next hc =>
    have hs : (conic q c : ℝ) ≤ tau q * q := by unfold tau; exact_mod_cast conic_le hq hc
    refine (mul_le_mul (div_le_div_of_nonneg_right (psi_le hq) (sq_nonneg _)) hs
      (by positivity) (by positivity)).trans ?_
    field_simp
    nlinarith only [pow_le_pow_left₀ hq'.le (totient_bound hq) 2]
  next => positivity

theorem density_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : a.Coprime b) (c : ℕ) :
    density (a * b) c * psi 1 = density a c * density b c := by
  have hd : deleted (a * b) = deleted a * deleted b := by
    unfold deleted
    rw [Nat.primeFactors_mul (by omega) (by omega), prod_union hc.disjoint_primeFactors]
  simp only [density, Nat.coprime_mul_iff_right, conic_mul ha hb hc, Nat.totient_mul hc,
    (psi_formula (Nat.mul_pos ha hb)).1, (psi_formula ha).1, (psi_formula hb).1, hd,
    Nat.cast_mul, mul_pow, div_eq_mul_inv, mul_inv]
  split_ifs <;> first | ring1 | tauto


def law (c q : ℕ) := density q c / psi 1

lemma law_one (c : ℕ) : law c 1 = 1 := by
  have hc : conic 1 c = 1 := by simp [conic, range_one, Nat.mod_one]
  simp [law, density, hc, psi_one.1.ne']

lemma law_nonneg (c : ℕ) {q : ℕ} (hq : 0 < q) : 0 ≤ law c q :=
  div_nonneg (density_nonneg hq _) psi_one.1.le

lemma law_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (c : ℕ) :
    law c (a*b) = law c a * law c b := by
  unfold law
  have hp := psi_one.1
  field_simp
  exact density_mul ha hb hab c

lemma law_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (c : ℕ) :
    law c (∏ p ∈ S, p) = ∏ p ∈ S, law c p := by
  induction S using Finset.induction_on with
  | empty => simp [law_one]
  | @insert p S hp ih =>
    have ha := hS p (mem_insert_self ..)
    have hb : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes ha (hb q hq)).mpr (by rintro rfl; contradiction)
    rw [prod_insert hp, prod_insert hp, law_mul ha.pos (prod_pos fun q hq => (hb q hq).pos) hc, ih hb]

lemma law_bound : ∃ B : ℝ, 0 < B ∧ ∀ c q : ℕ, 0 < q → law c q ≤ B / (q : ℝ) ^ (3/4 : ℝ) := by
  obtain ⟨C,hC,ht⟩ := divisor_count_le_rpow (show (0 : ℝ) < 1/16 by norm_num)
  refine ⟨C^4, by positivity, fun c q hq => ?_⟩
  have hp := psi_one.1
  have hq' : (0 : ℝ) < q := by positivity
  calc
    law c q ≤ (psi 1 * tau q ^ 4 / q) / psi 1 := div_le_div_of_nonneg_right (density_le hq _) hp.le
    _ = tau q ^ 4 / q := by field_simp
    _ ≤ (C * (q : ℝ) ^ (1/16 : ℝ)) ^ 4 / q := by unfold tau; gcongr; exact ht q hq
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hq'.le]
      field_simp
      rw [← Real.rpow_add hq']
      norm_num

lemma law_prime {c p : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (hc : c.Coprime p) :
    |law c p - 1/(p : ℝ)| ≤ 16 * (1 / (p : ℝ)^2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬ (p : ℤ) ∣ (c : ℤ) := by exact_mod_cast hp.coprime_iff_not_dvd.mp hc.symm
  have hn1 : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast (show ¬ p ∣ 1 from fun h => hp.ne_one (Nat.dvd_one.mp h))
  have hlc (a : ℤ) : -1 ≤ legendreSym p a ∧ legendreSym p a ≤ 1 := by
    rw [legendreSym, quadraticChar_apply, quadraticCharFun]
    split_ifs <;> norm_num
  have hcount : (p : ℝ)-3 ≤ conic p c ∧ (conic p c : ℝ) ≤ (p : ℝ)+1 := by
    have h := FiDiag.atPrime (p := p) (by omega) 1 1 c (by decide) hn
    simp only [hn1, ite_false] at h
    rw [conic_eq_count]
    exact_mod_cast (show (p : ℤ)-3 ≤ (FiDiag.count 1 1 c p : ℤ) ∧
        (FiDiag.count 1 1 c p : ℤ) ≤ (p : ℤ)+1 by
      rw [h]; constructor <;> linarith [hlc (-4*1*1),hlc (c*1)])
  have hχ : -1 ≤ (ZMod.χ₄ p : ℝ) ∧ (ZMod.χ₄ p : ℝ) ≤ 1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> norm_num
  have hx : (11 : ℝ) ≤ p := by exact_mod_cast hl
  have hψ := psi_one.1
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : 0 < (p : ℝ)-1 := by linarith
  have hp2 : 0 < (p : ℝ)-1-ZMod.χ₄ p := by linarith
  have he : law c p = conic p c / (((p : ℝ)-1)*((p : ℝ)-1-ZMod.χ₄ p)) := by
    rw [law,density,ite_eq_left hc,(psi_formula hp.pos).1,deleted,hp.primeFactors,prod_singleton,
      factor_eq hp,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,
      show 1 - (ZMod.χ₄ p : ℝ) / (p-1 : ℝ) = ((p : ℝ)-1-ZMod.χ₄ p)/(p-1) by field_simp]
    field_simp
  let D := ((p : ℝ)-1)*((p : ℝ)-1-ZMod.χ₄ p)
  have hd : (p : ℝ)^2 - 3*p ≤ D ∧ D ≤ (p : ℝ)^2 := by
    unfold D
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hχ.2 hp1.le, mul_le_mul_of_nonneg_left hχ.1 hp1.le]
  rw [he,div_sub_div _ _ (mul_pos hp1 hp2).ne' hp0.ne',abs_div,abs_of_pos (mul_pos (mul_pos hp1 hp2) hp0)]
  change |(conic p c : ℝ) * p - D * 1| / (D * p) ≤ _
  have hd0 : 0 < D := mul_pos hp1 hp2
  have hb : |(conic p c : ℝ) * p - D * 1| ≤ 4 * p := by
    rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_right hcount.1 hp0.le,
      mul_le_mul_of_nonneg_right hcount.2 hp0.le]
  refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
  field_simp
  nlinarith

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_aux
