import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisGaussPrimePowerCongruences

open scoped BigOperators
open scoped ArithmeticFunction.zeta

namespace OeisGaussDold


def doldSum (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * f (n / d)

def GaussCongruences (f : ℕ → ℤ) : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (m r : ℕ), 0 < m →
    f (m * p ^ (r + 1)) ≡ f (m * p ^ r) [ZMOD (p : ℤ) ^ (r + 1)]

private theorem divisors_mul_of_coprime {a b : ℕ} (hab : a.Coprime b)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun x => x.1 * x.2) := by
  classical
  ext d
  constructor
  · intro hd
    have hdvd : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    have hsplit : Nat.gcd d a * Nat.gcd d b = d :=
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr hdvd
    apply Finset.mem_image.mpr
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, hsplit⟩
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb⟩⟩
  · intro hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
    have hx : x ∈ a.divisors := (Finset.mem_product.mp hxy).1
    have hy : y ∈ b.divisors := (Finset.mem_product.mp hxy).2
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hx) (Nat.dvd_of_mem_divisors hy),
       Nat.mul_ne_zero ha hb⟩

private theorem mul_inj_on_divisors_of_coprime {a b : ℕ} (hab : a.Coprime b)
    {x x' y y' : ℕ} (hx : x ∈ a.divisors) (hy : y ∈ b.divisors)
    (hx' : x' ∈ a.divisors) (hy' : y' ∈ b.divisors)
    (h : x * y = x' * y') : x = x' ∧ y = y' := by
  have hxy : x ∣ x' :=
    (hab.of_dvd (Nat.dvd_of_mem_divisors hx) (Nat.dvd_of_mem_divisors hy')).dvd_of_dvd_mul_right (by
      rw [← h]
      exact dvd_mul_right x y)
  have hx'x : x' ∣ x :=
    (hab.of_dvd (Nat.dvd_of_mem_divisors hx') (Nat.dvd_of_mem_divisors hy)).dvd_of_dvd_mul_right (by
      rw [h]
      exact dvd_mul_right x' y')
  have hxx' : x = x' := Nat.dvd_antisymm hxy hx'x
  subst x'
  exact ⟨rfl, Nat.mul_left_cancel (Nat.pos_of_mem_divisors hx) h⟩

private theorem sum_divisors_mul_of_coprime {a b : ℕ} (hab : a.Coprime b)
    (ha : a ≠ 0) (hb : b ≠ 0) (h : ℕ → ℤ) :
    ∑ d ∈ (a * b).divisors, h d =
      ∑ x ∈ a.divisors, ∑ y ∈ b.divisors, h (x * y) := by
  classical
  rw [divisors_mul_of_coprime hab ha hb]
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ↑(a.divisors ×ˢ b.divisors) := by
    rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hx'y' heq
    have hx : x ∈ a.divisors := (Finset.mem_product.mp hxy).1
    have hy : y ∈ b.divisors := (Finset.mem_product.mp hxy).2
    have hx' : x' ∈ a.divisors := (Finset.mem_product.mp hx'y').1
    have hy' : y' ∈ b.divisors := (Finset.mem_product.mp hx'y').2
    obtain ⟨hxx', hyy'⟩ := mul_inj_on_divisors_of_coprime hab hx hy hx' hy' heq
    exact Prod.ext hxx' hyy'
  rw [Finset.sum_image hinj]
  rw [Finset.sum_product]

private theorem div_prime_pow_mul {p e k m y : ℕ} (hp : p.Prime)
    (hk : k ≤ e) (hy : y ∣ m) (hy0 : y ≠ 0) :
    (p ^ e * m) / (p ^ k * y) = p ^ (e - k) * (m / y) := by
  have hexp : k + (e - k) = e := by omega
  have hpow : p ^ e = p ^ k * p ^ (e - k) := by
    rw [← pow_add, hexp]
  have hym : y * (m / y) = m := Nat.mul_div_cancel' hy
  have hypos : 0 < y := Nat.pos_of_ne_zero hy0
  rw [hpow]
  calc
    (p ^ k * p ^ (e - k) * m) / (p ^ k * y) =
        (p ^ k * (p ^ (e - k) * m)) / (p ^ k * y) := by ring
    _ = (p ^ (e - k) * m) / y :=
      Nat.mul_div_mul_left _ _ (pow_pos hp.pos k)
    _ = p ^ (e - k) * (m / y) := by
      conv_lhs => rw [← hym]
      calc
        (p ^ (e - k) * (y * (m / y))) / y =
            (y * (p ^ (e - k) * (m / y))) / y := by ring
        _ = p ^ (e - k) * (m / y) := Nat.mul_div_cancel_left _ hypos

private theorem sum_range_moebius_prime_pow {p e : ℕ} (hp : p.Prime)
    (g : ℕ → ℤ) :
    (∑ k ∈ Finset.range (e + 1), ArithmeticFunction.moebius (p ^ k) * g k) =
      if e = 0 then g 0 else g 0 - g 1 := by
  induction e with
  | zero => simp [ArithmeticFunction.moebius_apply_one]
  | succ e ih =>
    by_cases he : e = 0
    · subst e
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
        sub_eq_add_neg]
    · rw [Finset.sum_range_succ, ih]
      have hk : e + 1 ≠ 1 := by omega
      have hmu : ArithmeticFunction.moebius (p ^ (e + 1)) = 0 := by
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega : e + 1 ≠ 0), if_neg hk]
      simp [he, hmu]

private theorem doldSum_prime_pow_mul {p e m : ℕ} (hp : p.Prime)
    (he : e ≠ 0) (hm : m ≠ 0) (hpm : ¬p ∣ m) (f : ℕ → ℤ) :
    doldSum f (p ^ e * m) =
      ∑ u ∈ m.divisors, ArithmeticFunction.moebius u *
        (f (p ^ e * (m / u)) - f (p ^ (e - 1) * (m / u))) := by
  have hcop : (p ^ e).Coprime m := (hp.coprime_pow_of_not_dvd hpm).symm
  calc
    doldSum f (p ^ e * m) =
        ∑ k ∈ Finset.range (e + 1), ∑ u ∈ m.divisors,
          ArithmeticFunction.moebius (p ^ k * u) * f ((p ^ e * m) / (p ^ k * u)) := by
      unfold doldSum
      rw [sum_divisors_mul_of_coprime hcop (pow_ne_zero e hp.ne_zero) hm]
      rw [Nat.sum_divisors_prime_pow hp]
    _ = ∑ u ∈ m.divisors, ∑ k ∈ Finset.range (e + 1),
          ArithmeticFunction.moebius (p ^ k * u) * f ((p ^ e * m) / (p ^ k * u)) := Finset.sum_comm
    _ = ∑ u ∈ m.divisors, ArithmeticFunction.moebius u *
          (f (p ^ e * (m / u)) - f (p ^ (e - 1) * (m / u))) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hud : u ∣ m := Nat.dvd_of_mem_divisors hu
      have hu0 : u ≠ 0 := (Nat.pos_of_mem_divisors hu).ne'
      calc
        (∑ k ∈ Finset.range (e + 1),
            ArithmeticFunction.moebius (p ^ k * u) * f ((p ^ e * m) / (p ^ k * u))) =
            ∑ k ∈ Finset.range (e + 1),
              ArithmeticFunction.moebius (p ^ k) * (ArithmeticFunction.moebius u * f (p ^ (e - k) * (m / u))) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' : k ≤ e := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
          have hku : (p ^ k).Coprime u :=
            (hcop.of_dvd_left (pow_dvd_pow p hk')).of_dvd_right hud
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hku,
            div_prime_pow_mul hp hk' hud hu0]
          ring
        _ = ArithmeticFunction.moebius u * (∑ k ∈ Finset.range (e + 1),
              ArithmeticFunction.moebius (p ^ k) * f (p ^ (e - k) * (m / u))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = ArithmeticFunction.moebius u * (f (p ^ e * (m / u)) - f (p ^ (e - 1) * (m / u))) := by
          rw [sum_range_moebius_prime_pow hp, if_neg he, Nat.sub_zero]

private theorem prime_pow_dvd_doldSum {p e m : ℕ} (hp : p.Prime)
    (he : e ≠ 0) (hm : m ≠ 0) (hpm : ¬p ∣ m) (f : ℕ → ℤ)
    (hf : GaussCongruences f) : (p : ℤ) ^ e ∣ doldSum f (p ^ e * m) := by
  rw [doldSum_prime_pow_mul hp he hm hpm f]
  apply Finset.dvd_sum
  intro u hu
  have hud : u ∣ m := Nat.dvd_of_mem_divisors hu
  have hupos : 0 < u := Nat.pos_of_mem_divisors hu
  have hmod := hf p hp (m / u) (e - 1) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hud) hupos)
  have he' : e - 1 + 1 = e := by omega
  have h : (p : ℤ) ^ e ∣
      f (p ^ (e - 1) * (m / u)) - f (p ^ e * (m / u)) := by
    simpa only [he', mul_comm] using Int.modEq_iff_dvd.mp hmod
  have hdvd : (p : ℤ) ^ e ∣
      f (p ^ e * (m / u)) - f (p ^ (e - 1) * (m / u)) := by
    have hneg := dvd_neg.mpr h
    simpa only [neg_sub] using hneg
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(ArithmeticFunction.moebius u) * k, ?_⟩
  rw [hk]
  ring

theorem dold_of_gauss {f : ℕ → ℤ} (hf : GaussCongruences f)
    {n : ℕ} (hn : 0 < n) : (n : ℤ) ∣ doldSum f n := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hprod :
      (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℤ)) ∣ doldSum f n := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hpq
      have hne : (⟨p, hp⟩ : n.primeFactors) ≠ ⟨q, hq⟩ := by
        intro h
        exact hpq (congrArg Subtype.val h)
      have hcop : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
        Nat.pairwise_coprime_pow_primeFactors_factorization hne
      exact hcop.isCoprime
    · intro p hp
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
      have hepos : 0 < n.factorization p := hpprime.factorization_pos_of_dvd hn0 hpdvd
      have h := prime_pow_dvd_doldSum hpprime hepos.ne'
        (Nat.ordCompl_pos p hn0).ne' (Nat.not_dvd_ordCompl hpprime hn0) f hf
      have hn_eq : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
        Nat.ordProj_mul_ordCompl_eq_self n p
      rw [hn_eq] at h
      simpa only [Nat.cast_pow] using h
  have hcast :
      (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℤ)) = (n : ℤ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  rwa [hcast] at hprod

private theorem prime_pow_dvd_of_dvd_mul_not_dvd {p m r d : ℕ}
    (hp : p.Prime) (hm : m ≠ 0) (hd0 : d ≠ 0)
    (hdN : d ∣ m * p ^ (r + 1)) (hdM : ¬d ∣ m * p ^ r) :
    p ^ (r + 1) ∣ d := by
  have hM0 : m * p ^ r ≠ 0 := Nat.mul_ne_zero hm (pow_ne_zero r hp.ne_zero)
  have hN0 : m * p ^ (r + 1) ≠ 0 := Nat.mul_ne_zero hm (pow_ne_zero (r + 1) hp.ne_zero)
  have hleN : d.factorization ≤ (m * p ^ (r + 1)).factorization :=
    (Nat.factorization_le_iff_dvd hd0 hN0).mpr hdN
  have hnle : ¬d.factorization ≤ (m * p ^ r).factorization := by
    intro hle
    exact hdM ((Nat.factorization_le_iff_dvd hd0 hM0).mp hle)
  have hex : ∃ q, (m * p ^ r).factorization q < d.factorization q := by
    by_contra h
    push_neg at h
    exact hnle (Finsupp.le_def.mpr h)
  obtain ⟨q, hq⟩ := hex
  have hqp : q = p := by
    by_contra hne
    have hfac : (m * p ^ (r + 1)).factorization q = (m * p ^ r).factorization q := by
      rw [show m * p ^ (r + 1) = (m * p ^ r) * p by ring,
        Nat.factorization_mul hM0 hp.ne_zero]
      simp [hp.factorization, hne, Ne.symm hne]
    have hle := hleN q
    rw [hfac] at hle
    exact (not_lt_of_ge hle) hq
  subst q
  have hfacp : (m * p ^ (r + 1)).factorization p = (m * p ^ r).factorization p + 1 := by
    rw [show m * p ^ (r + 1) = (m * p ^ r) * p by ring,
      Nat.factorization_mul hM0 hp.ne_zero]
    simp [hp.factorization]
  have hpr : p ^ r ∣ m * p ^ r := ⟨m, by ring⟩
  have hr : r ≤ (m * p ^ r).factorization p :=
    (hp.pow_dvd_iff_le_factorization hM0).mp hpr
  have hd : r + 1 ≤ d.factorization p := by omega
  exact (hp.pow_dvd_iff_le_factorization hd0).mpr hd

theorem gauss_of_dold {f : ℕ → ℤ}
    (h : ∀ n : ℕ, 0 < n → (n : ℤ) ∣ doldSum f n) : GaussCongruences f := by
  classical
  let b : ℕ → ℤ := fun n => if n = 0 then 0 else doldSum f n / (n : ℤ)
  have hb (n : ℕ) (hn : 0 < n) : (n : ℤ) * b n = doldSum f n := by
    dsimp [b]
    rw [if_neg hn.ne', mul_comm]
    exact Int.ediv_mul_cancel (h n hn)
  let F : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else f n, by simp⟩
  let G : ArithmeticFunction ℤ :=
    ⟨fun n => if n = 0 then 0 else (n : ℤ) * b n, by simp⟩
  have hSF (n : ℕ) (hn : 0 < n) : (ArithmeticFunction.moebius * F) n = doldSum f n := by
    unfold doldSum
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d q => ArithmeticFunction.moebius d * F q)]
    apply Finset.sum_congr rfl
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdivpos : 0 < n / d := Nat.div_pos (Nat.divisor_le hd) hdpos
    simp [F, hdivpos.ne']
  have hG (n : ℕ) (hn : 0 < n) : G n = doldSum f n := by
    simp only [G, ArithmeticFunction.coe_mk, if_neg hn.ne']
    exact hb n hn
  have hS : (ArithmeticFunction.moebius * F) = G := by
    apply ArithmeticFunction.ext
    intro n
    by_cases hn : n = 0
    · subst n
      simp [F, G]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [hSF n hnpos, hG n hnpos]
  have hFG : F = ζ * G := by
    calc
      F = 1 * F := (one_mul F).symm
      _ = ((ζ : ArithmeticFunction ℤ) * ArithmeticFunction.moebius) * F := by
        rw [ArithmeticFunction.coe_zeta_mul_moebius]
      _ = ζ * (ArithmeticFunction.moebius * F) := mul_assoc _ _ _
      _ = ζ * G := by rw [hS]
  have hFsum (n : ℕ) (hn : 0 < n) :
      f n = ∑ d ∈ n.divisors, (d : ℤ) * b d := by
    calc
      f n = F n := by simp [F, hn.ne']
      _ = (ζ * G) n := congrArg (fun A : ArithmeticFunction ℤ => A n) hFG
      _ = ∑ d ∈ n.divisors, G d := ArithmeticFunction.coe_zeta_mul_apply
      _ = ∑ d ∈ n.divisors, (d : ℤ) * b d := by
        apply Finset.sum_congr rfl
        intro d hd
        simp [G, (Nat.pos_of_mem_divisors hd).ne']
  intro p hp m r hm
  let N := m * p ^ (r + 1)
  let M := m * p ^ r
  have hN : 0 < N := Nat.mul_pos hm (pow_pos hp.pos (r + 1))
  have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos r)
  have hMN : M ∣ N := ⟨p, by dsimp [M, N]; ring⟩
  have hsub : M.divisors ⊆ N.divisors := Nat.divisors_subset_of_dvd hN.ne' hMN
  have hdiff : f N - f M =
      ∑ d ∈ N.divisors \ M.divisors, (d : ℤ) * b d := by
    rw [hFsum N hN, hFsum M hM, ← Finset.sum_sdiff hsub]
    ring
  have hdvd : (p : ℤ) ^ (r + 1) ∣ f N - f M := by
    rw [hdiff]
    apply Finset.dvd_sum
    intro d hd
    have hdmemN : d ∈ N.divisors := (Finset.mem_sdiff.mp hd).1
    have hdnotM : d ∉ M.divisors := (Finset.mem_sdiff.mp hd).2
    have hdN : d ∣ N := Nat.dvd_of_mem_divisors hdmemN
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hdmemN).ne'
    have hdM : ¬d ∣ M := by
      intro hdvdM
      exact hdnotM (Nat.mem_divisors.mpr ⟨hdvdM, hM.ne'⟩)
    have hpow := prime_pow_dvd_of_dvd_mul_not_dvd hp hm.ne' hd0
      (by simpa [N] using hdN) (by simpa [M] using hdM)
    have hpowZ : (p : ℤ) ^ (r + 1) ∣ (d : ℤ) := by
      exact_mod_cast hpow
    obtain ⟨k, hk⟩ := hpowZ
    refine ⟨k * b d, ?_⟩
    rw [hk]
    ring
  have hmodEq : f M ≡ f N [ZMOD (p : ℤ) ^ (r + 1)] :=
    Int.modEq_iff_dvd.mpr hdvd
  simpa [N, M] using hmodEq.symm

theorem gauss_iff_dold (f : ℕ → ℤ) :
    GaussCongruences f ↔ ∀ n : ℕ, 0 < n → (n : ℤ) ∣ doldSum f n :=
  ⟨fun hf _ hn => dold_of_gauss hf hn, fun h => gauss_of_dold h⟩

theorem doldSum_pow_dvd (a : ℤ) (n : ℕ) (hn : 0 < n) :
    (n : ℤ) ∣ ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * a ^ (n / d) := by
  exact dold_of_gauss (f := fun k => a ^ k)
    (fun p hp m r _ => Conjectures.EmberEdisonNumberTheory.OeisGaussPrimePowerCongruences p hp a m r) hn

end OeisGaussDold
