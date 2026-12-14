import Mathlib
import Conjectures.Goldbach.PrimeLocalCompatibleColors
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterWeight

/-!
Unified Selberg-Maynard divisor-moment upper bounds for `cLcm` (denominator `lcm (d i) (e i)`)
and `cPhi` (denominator `φ (lcm (d i) (e i))`) restricted to tuples `qt` dividing `lcm d e`.
-/

namespace MatomakiShao2017

open Finset BigOperators TZPS MaynardExpCluster PrimeLocalCompatibleColors

noncomputable section

/-- Valid frequency-factorization tuples `qt : Fin K → ℕ` with `qt j = 1` and `∏ qt i ≤ Q`. -/
def QTuple (K Q W : ℕ) (j : Fin K) : Finset (Fin K → ℕ) :=
  (TupleBox K Q W).filter (fun qt => qt j = 1)

/-- `1 / lcm` Maynard quadratic sum restricted to pairs `(d, e)` with `qt i ∣ lcm (d i) (e i)`. -/
def cLcm (K R W : ℕ) (j : Fin K) (lam : (Fin K → ℕ) → ℝ) (qt : Fin K → ℕ) : ℝ :=
  ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
    ∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
      if (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) ∧ (∀ i : Fin K, qt i ∣ Nat.lcm (d i) (e i)) then
        lam d * lam e / (∏ i : Fin K, (Nat.lcm (d i) (e i) : ℝ))
      else 0

/-- `1 / φ(lcm)` Maynard quadratic sum restricted to pairs `(d, e)` with `qt i ∣ lcm (d i) (e i)`. -/
def cPhi (K R W : ℕ) (j : Fin K) (lam : (Fin K → ℕ) → ℝ) (qt : Fin K → ℕ) : ℝ :=
  ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
    ∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
      if (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) ∧ (∀ i : Fin K, qt i ∣ Nat.lcm (d i) (e i)) then
        lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ))
      else 0

lemma cPhi_one_eq_Q2 (K R W : ℕ) (j : Fin K) (lam : (Fin K → ℕ) → ℝ) :
    cPhi K R W j lam (fun _ => 1) = Q2 R W j lam := by
  unfold cPhi Q2
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  simp

/-- Multiplicative expansion of `f : ℕ → ℝ` over prime factors of a squarefree `n`. -/
private lemma mul_eq_prod_primeFactors {W n : ℕ} {f : ℕ → ℝ}
    (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, Squarefree a → Squarefree b → Nat.Coprime a W → Nat.Coprime b W →
      Nat.Coprime a b → f (a * b) = f a * f b)
    (hsq : Squarefree n) (hcop : Nat.Coprime n W) :
    f n = ∏ p ∈ n.primeFactors, f p := by
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ Nat.Coprime p W) →
      f (∏ p ∈ s, p) = ∏ p ∈ s, f p := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hf1
    | @insert p s hps ih =>
      intro hs
      have hp := hs p (Finset.mem_insert_self p s)
      have hs' : ∀ q ∈ s, q.Prime ∧ Nat.Coprime q W := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hsq_s_gen : ∀ s0 : Finset ℕ, (∀ q ∈ s0, q.Prime ∧ Nat.Coprime q W) → Squarefree (∏ q ∈ s0, q) := fun s0 => by
        induction s0 using Finset.induction_on with
        | empty => intro _; simp
        | @insert q t hqt iht =>
          intro hst
          have hq := hst q (Finset.mem_insert_self q t)
          have ht' : ∀ r ∈ t, r.Prime ∧ Nat.Coprime r W := fun r hr => hst r (Finset.mem_insert_of_mem hr)
          rw [Finset.prod_insert hqt]
          exact (Nat.squarefree_mul (Nat.Coprime.prod_right fun r hr =>
            (Nat.coprime_primes hq.1 (ht' r hr).1).mpr (fun h => hqt (h ▸ hr)))).mpr ⟨hq.1.squarefree, iht ht'⟩
      have hsq_s : Squarefree (∏ q ∈ s, q) := hsq_s_gen s hs'
      have hcp_s : Nat.Coprime (∏ q ∈ s, q) W := Nat.Coprime.prod_left fun q hq => (hs' q hq).2
      have hcp : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp.1 (hs' q hq).1).mpr (fun h => hps (h ▸ hq))
      rw [Finset.prod_insert hps, Finset.prod_insert hps, hfmul p _ hp.1.squarefree hsq_s hp.2 hcp_s hcp, ih hs']
  conv_lhs => rw [squarefree_eq_prod_primeFactors hsq]
  exact hgen n.primeFactors fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)⟩

private lemma gcd_mul_right_coprime_cdm {x a b : ℕ} (hab : Nat.Coprime a b) :
    Nat.gcd x a * Nat.gcd x b = Nat.gcd x (a * b) := by
  have hcg := (hab.coprime_dvd_left (Nat.gcd_dvd_right x a)).coprime_dvd_right (Nat.gcd_dvd_right x b)
  refine Nat.dvd_antisymm
    (Nat.dvd_gcd (hcg.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))) ?_
  by_cases h0 : Nat.gcd x (a * b) = 0
  · rcases Nat.gcd_eq_zero_iff.mp h0 with ⟨rfl, _⟩; simp
  · set g := Nat.gcd x (a * b)
    set ga := Nat.gcd g a
    have hga : 0 < ga := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero h0)
    have hdb : g / ga ∣ b := (Nat.coprime_div_gcd_div_gcd hga).dvd_of_dvd_mul_left <|
      Nat.dvd_of_mul_dvd_mul_left hga (by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left g a), ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right g a)]; exact Nat.gcd_dvd_right x _)
    rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left g a)]
    exact mul_dvd_mul (Nat.dvd_gcd ((Nat.gcd_dvd_left g a).trans (Nat.gcd_dvd_left x _)) (Nat.gcd_dvd_right g a))
      (Nat.dvd_gcd ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left g a)).trans (Nat.gcd_dvd_left x _)) hdb)

private lemma divisors_mul_coprime_cdm {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (hcop : Nat.Coprime p m) :
    (p * m).divisors = (p.divisors ×ˢ m.divisors).image (fun x => x.1 * x.2) ∧
    (∀ x ∈ p.divisors ×ˢ m.divisors, ∀ y ∈ p.divisors ×ˢ m.divisors, x.1 * x.2 = y.1 * y.2 → x = y) := by
  refine ⟨?_, ?_⟩
  · ext x; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, ne_eq]
    constructor
    · rintro ⟨hx, _⟩
      exact ⟨(Nat.gcd x p, Nat.gcd x m), ⟨⟨Nat.gcd_dvd_right _ _, hp.ne'⟩, ⟨Nat.gcd_dvd_right _ _, hm.ne'⟩⟩,
        by rw [gcd_mul_right_coprime_cdm hcop, Nat.gcd_eq_left hx]⟩
    · rintro ⟨⟨x₁, x₂⟩, ⟨⟨h1, _⟩, ⟨h2, _⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul h1 h2, (Nat.mul_pos hp hm).ne'⟩
  · rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy heq
    have hx1 := (Nat.mem_divisors.mp (Finset.mem_product.mp hx).1).1
    have hx2 := (Nat.mem_divisors.mp (Finset.mem_product.mp hx).2).1
    have hy1 := (Nat.mem_divisors.mp (Finset.mem_product.mp hy).1).1
    have hy2 := (Nat.mem_divisors.mp (Finset.mem_product.mp hy).2).1
    have h1 : x₁ = y₁ := Nat.dvd_antisymm
      (((hcop.coprime_dvd_left hx1).coprime_dvd_right hy2).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right _ _))
      (((hcop.coprime_dvd_left hy1).coprime_dvd_right hx2).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right _ _))
    exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hx1 hp) (h1 ▸ heq))

/-- Squarefree inclusion-exclusion for `q ∣ Nat.lcm a b`. -/
private lemma ind_dvd_lcm_eq_sum {q a b : ℕ} (hq : Squarefree q) :
    (if q ∣ Nat.lcm a b then (1 : ℝ) else 0) =
      ∑ u ∈ q.divisors, ∑ v ∈ q.divisors,
        if Nat.lcm u v = q ∧ u ∣ a ∧ v ∣ b then (-1 : ℝ) ^ (Nat.gcd u v).primeFactors.card else 0 := by
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (if (∏ p ∈ s, p) ∣ Nat.lcm a b then (1 : ℝ) else 0) =
        ∑ u ∈ (∏ p ∈ s, p).divisors, ∑ v ∈ (∏ p ∈ s, p).divisors,
          if Nat.lcm u v = ∏ p ∈ s, p ∧ u ∣ a ∧ v ∣ b then (-1 : ℝ) ^ (Nat.gcd u v).primeFactors.card else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty, one_dvd, ↓reduceIte, Nat.divisors_one, Finset.sum_singleton,
        Nat.lcm_self, Nat.gcd_self, Nat.primeFactors_one, Finset.card_empty, pow_zero, and_self]
    | @insert p s hps ih =>
      intro hs
      have hp : p.Prime := hs p (Finset.mem_insert_self p s)
      have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
      set m := ∏ r ∈ s, r
      have hm_pos : 0 < m := Finset.prod_pos fun r hr => (hs' r hr).pos
      have hcop : Nat.Coprime p m := Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hp (hs' r hr)).mpr (fun h => hps (h ▸ hr))
      obtain ⟨hdiv_prod, hinj⟩ := divisors_mul_coprime_cdm hp.pos hm_pos hcop
      have hfactor : ∀ u₁ ∈ p.divisors, ∀ u₂ ∈ m.divisors, ∀ v₁ ∈ p.divisors, ∀ v₂ ∈ m.divisors,
          (if Nat.lcm (u₁ * u₂) (v₁ * v₂) = p * m ∧ u₁ * u₂ ∣ a ∧ v₁ * v₂ ∣ b then
            (-1 : ℝ) ^ (Nat.gcd (u₁ * u₂) (v₁ * v₂)).primeFactors.card else 0) =
          (if Nat.lcm u₁ v₁ = p ∧ u₁ ∣ a ∧ v₁ ∣ b then (-1 : ℝ) ^ (Nat.gcd u₁ v₁).primeFactors.card else 0) *
          (if Nat.lcm u₂ v₂ = m ∧ u₂ ∣ a ∧ v₂ ∣ b then (-1 : ℝ) ^ (Nat.gcd u₂ v₂).primeFactors.card else 0) := by
        intro u₁ hu1 u₂ hu2 v₁ hv1 v₂ hv2
        have du1 := (Nat.mem_divisors.mp hu1).1
        have du2 := (Nat.mem_divisors.mp hu2).1
        have dv1 := (Nat.mem_divisors.mp hv1).1
        have dv2 := (Nat.mem_divisors.mp hv2).1
        have hl1 : Nat.lcm u₁ v₁ ∣ p := Nat.lcm_dvd du1 dv1
        have hl2 : Nat.lcm u₂ v₂ ∣ m := Nat.lcm_dvd du2 dv2
        have hlcop : Nat.Coprime (Nat.lcm u₁ v₁) (Nat.lcm u₂ v₂) := (hcop.coprime_dvd_left hl1).coprime_dvd_right hl2
        have hlcm_eq : Nat.lcm (u₁ * u₂) (v₁ * v₂) = Nat.lcm u₁ v₁ * Nat.lcm u₂ v₂ := by
          refine Nat.dvd_antisymm
            (Nat.lcm_dvd (mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _))
              (mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)))
            (hlcop.mul_dvd_of_dvd_of_dvd
              (Nat.lcm_dvd ((dvd_mul_right u₁ u₂).trans (Nat.dvd_lcm_left _ _))
                ((dvd_mul_right v₁ v₂).trans (Nat.dvd_lcm_right _ _)))
              (Nat.lcm_dvd ((dvd_mul_left u₂ u₁).trans (Nat.dvd_lcm_left _ _))
                ((dvd_mul_left v₂ v₁).trans (Nat.dvd_lcm_right _ _))))
        have hiff_l : Nat.lcm (u₁ * u₂) (v₁ * v₂) = p * m ↔ Nat.lcm u₁ v₁ = p ∧ Nat.lcm u₂ v₂ = m := by
          rw [hlcm_eq]
          constructor
          · intro h
            have he := hinj (Nat.lcm u₁ v₁, Nat.lcm u₂ v₂) (Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hl1, hp.ne_zero⟩,
              Nat.mem_divisors.mpr ⟨hl2, hm_pos.ne'⟩⟩) (p, m) (Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hp.ne_zero⟩,
              Nat.mem_divisors.mpr ⟨dvd_refl _, hm_pos.ne'⟩⟩) h
            exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
          · rintro ⟨h1, h2⟩; rw [h1, h2]
        have hiff_a : u₁ * u₂ ∣ a ↔ u₁ ∣ a ∧ u₂ ∣ a :=
          ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
            fun ⟨h1, h2⟩ => ((hcop.coprime_dvd_left du1).coprime_dvd_right du2).mul_dvd_of_dvd_of_dvd h1 h2⟩
        have hiff_b : v₁ * v₂ ∣ b ↔ v₁ ∣ b ∧ v₂ ∣ b :=
          ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
            fun ⟨h1, h2⟩ => ((hcop.coprime_dvd_left dv1).coprime_dvd_right dv2).mul_dvd_of_dvd_of_dvd h1 h2⟩
        have hgcop : Nat.Coprime (Nat.gcd u₁ v₁) (Nat.gcd u₂ v₂) :=
          (hcop.coprime_dvd_left ((Nat.gcd_dvd_left _ _).trans du1)).coprime_dvd_right ((Nat.gcd_dvd_left _ _).trans du2)
        have hgcd_eq : Nat.gcd (u₁ * u₂) (v₁ * v₂) = Nat.gcd u₁ v₁ * Nat.gcd u₂ v₂ := by
          have hcv : Nat.Coprime v₁ v₂ := (hcop.coprime_dvd_left dv1).coprime_dvd_right dv2
          have hcu : Nat.Coprime u₁ u₂ := (hcop.coprime_dvd_left du1).coprime_dvd_right du2
          have ha1 : Nat.gcd (u₁ * u₂) v₁ = Nat.gcd u₁ v₁ := by
            rw [Nat.gcd_comm, ← gcd_mul_right_coprime_cdm hcu,
              ((hcop.coprime_dvd_left dv1).coprime_dvd_right du2).gcd_eq_one, mul_one, Nat.gcd_comm]
          have ha2 : Nat.gcd (u₁ * u₂) v₂ = Nat.gcd u₂ v₂ := by
            rw [Nat.gcd_comm, ← gcd_mul_right_coprime_cdm hcu,
              ((hcop.symm.coprime_dvd_left dv2).coprime_dvd_right du1).gcd_eq_one, one_mul, Nat.gcd_comm]
          rw [← gcd_mul_right_coprime_cdm hcv, ha1, ha2]
        simp only [hiff_l, hiff_a, hiff_b]
        by_cases h1 : Nat.lcm u₁ v₁ = p ∧ u₁ ∣ a ∧ v₁ ∣ b <;> by_cases h2 : Nat.lcm u₂ v₂ = m ∧ u₂ ∣ a ∧ v₂ ∣ b
        · rw [ite_eq_left ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, ⟨h1.2.2, h2.2.2⟩⟩, ite_eq_left h1, ite_eq_left h2,
            hgcd_eq, hgcop.primeFactors_mul,
            Finset.card_union_of_disjoint hgcop.disjoint_primeFactors, pow_add]
        · rw [ite_eq_right (fun h => h2 ⟨h.1.2, h.2.1.2, h.2.2.2⟩), ite_eq_right h2, mul_zero]
        · rw [ite_eq_right (fun h => h1 ⟨h.1.1, h.2.1.1, h.2.2.1⟩), ite_eq_right h1, zero_mul]
        · rw [ite_eq_right (fun h => h1 ⟨h.1.1, h.2.1.1, h.2.2.1⟩), ite_eq_right h1, zero_mul]
      have hprime_case : (if p ∣ Nat.lcm a b then (1 : ℝ) else 0) =
          ∑ u₁ ∈ p.divisors, ∑ v₁ ∈ p.divisors,
            if Nat.lcm u₁ v₁ = p ∧ u₁ ∣ a ∧ v₁ ∣ b then (-1 : ℝ) ^ (Nat.gcd u₁ v₁).primeFactors.card else 0 := by
        rw [hp.divisors]
        simp only [Finset.sum_pair hp.ne_one.symm, Nat.lcm_self, Nat.lcm_one_left, Nat.lcm_one_right,
          Nat.gcd_self, Nat.gcd_one_left, Nat.gcd_one_right, one_dvd, true_and, and_true,
          Nat.primeFactors_one, Finset.card_empty, pow_zero, hp.primeFactors, Finset.card_singleton, pow_one,
          hp.ne_one.symm, false_and, ↓reduceIte, zero_add]
        have hdvd_iff : p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
          constructor
          · intro h
            by_cases ha0 : a = 0
            · left; simp [ha0]
            · by_cases hb0 : b = 0
              · right; simp [hb0]
              · exact hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul a b))
          · rintro (h | h)
            · exact h.trans (Nat.dvd_lcm_left a b)
            · exact h.trans (Nat.dvd_lcm_right a b)
        simp only [hdvd_iff]
        by_cases ha : p ∣ a <;> by_cases hb : p ∣ b <;> simp [ha, hb]
      rw [Finset.prod_insert hps]
      have hmul_iff : p * m ∣ Nat.lcm a b ↔ p ∣ Nat.lcm a b ∧ m ∣ Nat.lcm a b :=
        ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
          fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
      have hlhs : (if p * m ∣ Nat.lcm a b then (1 : ℝ) else 0) =
          (if p ∣ Nat.lcm a b then (1 : ℝ) else 0) * (if m ∣ Nat.lcm a b then (1 : ℝ) else 0) := by
        simp only [hmul_iff]; by_cases h1 : p ∣ Nat.lcm a b <;> by_cases h2 : m ∣ Nat.lcm a b <;> simp [h1, h2]
      rw [hlhs, hprime_case, ih hs', hdiv_prod, Finset.sum_image hinj, Finset.sum_product]
      have hrhs : ∀ u₁ ∈ p.divisors, ∀ u₂ ∈ m.divisors,
          ∑ v ∈ (p.divisors ×ˢ m.divisors).image (fun x => x.1 * x.2),
            (if Nat.lcm (u₁ * u₂) v = p * m ∧ u₁ * u₂ ∣ a ∧ v ∣ b then (-1 : ℝ) ^ (Nat.gcd (u₁ * u₂) v).primeFactors.card else 0) =
          (∑ v₁ ∈ p.divisors, if Nat.lcm u₁ v₁ = p ∧ u₁ ∣ a ∧ v₁ ∣ b then (-1 : ℝ) ^ (Nat.gcd u₁ v₁).primeFactors.card else 0) *
          (∑ v₂ ∈ m.divisors, if Nat.lcm u₂ v₂ = m ∧ u₂ ∣ a ∧ v₂ ∣ b then (-1 : ℝ) ^ (Nat.gcd u₂ v₂).primeFactors.card else 0) := by
        intro u₁ hu1 u₂ hu2
        rw [Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun v₁ hv1 => Finset.sum_congr rfl fun v₂ hv2 => hfactor u₁ hu1 u₂ hu2 v₁ hv1 v₂ hv2
      symm
      calc
        ∑ u₁ ∈ p.divisors, ∑ u₂ ∈ m.divisors, _
            = ∑ u₁ ∈ p.divisors, ∑ u₂ ∈ m.divisors,
                (∑ v₁ ∈ p.divisors, if Nat.lcm u₁ v₁ = p ∧ u₁ ∣ a ∧ v₁ ∣ b then (-1 : ℝ) ^ (Nat.gcd u₁ v₁).primeFactors.card else 0) *
                (∑ v₂ ∈ m.divisors, if Nat.lcm u₂ v₂ = m ∧ u₂ ∣ a ∧ v₂ ∣ b then (-1 : ℝ) ^ (Nat.gcd u₂ v₂).primeFactors.card else 0) :=
              Finset.sum_congr rfl fun u₁ hu1 => Finset.sum_congr rfl fun u₂ hu2 => hrhs u₁ hu1 u₂ hu2
        _ = _ := by rw [Finset.sum_mul_sum]
  conv_lhs => rw [squarefree_eq_prod_primeFactors hq]
  conv_rhs => rw [squarefree_eq_prod_primeFactors hq]
  exact hgen q.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

/-- For squarefree `a, b`, `1 / lcm a b = (1 / a) * (1 / b) * ∑_{g ∣ gcd a b} φ(g)`. -/
private lemma inv_lcm_eq_sum_totient {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (1 : ℝ) / (Nat.lcm a b : ℝ) =
      ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ)) * ∑ g ∈ (Nat.gcd a b).divisors, (g.totient : ℝ) := by
  have hg : ∑ g ∈ (Nat.gcd a b).divisors, (g.totient : ℝ) = (Nat.gcd a b : ℝ) := by
    exact_mod_cast Nat.sum_totient (Nat.gcd a b)
  rw [hg]
  have hmul : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  have hlpos : (Nat.lcm a b : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos ha hb).ne'
  field_simp [show (a : ℝ) ≠ 0 by positivity, show (b : ℝ) ≠ 0 by positivity, hlpos]
  linarith

/-- For odd squarefree `a, b`, `1 / φ(lcm a b) = (1 / φ(a)) * (1 / φ(b)) * ∑_{g ∣ gcd a b} totient2 g`. -/
private lemma inv_totient_lcm_eq_sum_totient2 {W a b : ℕ} (h2W : 2 ∣ W)
    (ha : Squarefree a) (hb : Squarefree b) (haW : Nat.Coprime a W) (hbW : Nat.Coprime b W) :
    (1 : ℝ) / ((Nat.lcm a b).totient : ℝ) =
      ((1 : ℝ) / (a.totient : ℝ)) * ((1 : ℝ) / (b.totient : ℝ)) *
        ∑ g ∈ (Nat.gcd a b).divisors, (totient2 g : ℝ) := by
  have hgsq : Squarefree (Nat.gcd a b) := ha.squarefree_of_dvd (Nat.gcd_dvd_left a b)
  have hgW : Nat.Coprime (Nat.gcd a b) W := haW.coprime_dvd_left (Nat.gcd_dvd_left a b)
  have hodd : ∀ p ∈ (Nat.gcd a b).primeFactors, 3 ≤ p := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := fun h2 => hpp.not_dvd_one (hgW.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (h2 ▸ h2W))
    have := hpp.two_le; omega
  have hsum : ∑ g ∈ (Nat.gcd a b).divisors, (totient2 g : ℝ) = ((Nat.gcd a b).totient : ℝ) := by
    have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 3 ≤ p) →
        ∑ g ∈ (∏ p ∈ s, p).divisors, (totient2 g : ℝ) = ((∏ p ∈ s, p).totient : ℝ) := fun s => by
      induction s using Finset.induction_on with
      | empty => intro _; simp [totient2_one]
      | @insert p s hps ih =>
        intro hs
        have hp := hs p (Finset.mem_insert_self p s)
        have hs' : ∀ r ∈ s, r.Prime ∧ 3 ≤ r := fun r hr => hs r (Finset.mem_insert_of_mem hr)
        set m := ∏ r ∈ s, r
        have hm_pos : 0 < m := Finset.prod_pos fun r hr => (hs' r hr).1.pos
        have hcop : Nat.Coprime p m := Nat.Coprime.prod_right fun r hr =>
          (Nat.coprime_primes hp.1 (hs' r hr).1).mpr (fun h => hps (h ▸ hr))
        obtain ⟨hdiv, hinj⟩ := divisors_mul_coprime_cdm hp.1.pos hm_pos hcop
        rw [Finset.prod_insert hps, hdiv, Finset.sum_image hinj, Finset.sum_product]
        have hfac : ∀ g₁ ∈ p.divisors, ∀ g₂ ∈ m.divisors,
            (totient2 (g₁ * g₂) : ℝ) = (totient2 g₁ : ℝ) * (totient2 g₂ : ℝ) := fun g₁ hg1 g₂ hg2 => by
          have d1 := (Nat.mem_divisors.mp hg1).1
          have d2 := (Nat.mem_divisors.mp hg2).1
          exact_mod_cast totient2_mul_coprime ((hcop.coprime_dvd_left d1).coprime_dvd_right d2)
            (Nat.pos_of_dvd_of_pos d1 hp.1.pos).ne' (Nat.pos_of_dvd_of_pos d2 hm_pos).ne'
        rw [Finset.sum_congr rfl fun g₁ hg1 => (Finset.sum_congr rfl fun g₂ hg2 => hfac g₁ hg1 g₂ hg2).trans (Finset.mul_sum _ _ _).symm,
          ← Finset.sum_mul, ih hs', Nat.totient_mul hcop, Nat.cast_mul, hp.1.divisors,
          Finset.sum_pair hp.1.ne_one.symm, totient2_one, totient2_prime hp.1, Nat.totient_prime hp.1]
        have hp2 := hp.2
        have hsub : (1 : ℝ) + ((p - 2 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 + (p - 2) = p - 1)
        rw [Nat.cast_one, hsub]
    conv_lhs => rw [squarefree_eq_prod_primeFactors hgsq]
    conv_rhs => rw [squarefree_eq_prod_primeFactors hgsq]
    exact hgen (Nat.gcd a b).primeFactors fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hodd p hp⟩
  rw [hsum]
  have hphi_mul : ((Nat.gcd a b).totient : ℝ) * ((Nat.lcm a b).totient : ℝ) = (a.totient : ℝ) * (b.totient : ℝ) := by
    set g := Nat.gcd a b
    have hg_a : g ∣ a := Nat.gcd_dvd_left a b
    have hg_b : g ∣ b := Nat.gcd_dvd_right a b
    have hca : Nat.Coprime g (a / g) := coprime_div_of_squarefree ha hg_a
    have hcb : Nat.Coprime g (b / g) := coprime_div_of_squarefree hb hg_b
    have hcab : Nat.Coprime (a / g) (b / g) := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha.ne_zero))
    have hae : a = g * (a / g) := (Nat.mul_div_cancel' hg_a).symm
    have hbe : b = g * (b / g) := (Nat.mul_div_cancel' hg_b).symm
    have hle : Nat.lcm a b = g * (a / g) * (b / g) := by
      have h1 := Nat.gcd_mul_lcm a b; have hg0 : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha.ne_zero); nlinarith [hae, hbe]
    have hnat : g.totient * (Nat.lcm a b).totient = a.totient * b.totient := by
      conv_lhs => rw [hle, Nat.totient_mul (hcb.mul_left hcab), Nat.totient_mul hca]
      conv_rhs => rw [hae, hbe, Nat.totient_mul hca, Nat.totient_mul hcb]
      ring
    exact_mod_cast hnat
  have ha0 : (a.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha.ne_zero)).ne'
  have hb0 : (b.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hb.ne_zero)).ne'
  have hl0 : ((Nat.lcm a b).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.lcm_pos (Nat.pos_of_ne_zero ha.ne_zero) (Nat.pos_of_ne_zero hb.ne_zero))).ne'
  field_simp [ha0, hb0, hl0]
  linarith

/-- Change-of-weight bound `∑_{t ∈ Tj} Ymarg(t)^2 / ∏ totient2(t i) ≤ (3 / 2) * D2_diag`. -/
private lemma sum_Ymarg_sq_div_totient2_le {K R D : ℕ} (hD10 : 10 ≤ D) (hKD : 16 * K ≤ D)
    (j : Fin K) (y : (Fin K → ℕ) → ℝ)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r) :
    ∑ t ∈ (TupleBox K R (TZPS.primorial D)).filter (fun t => t j = 1),
      (Ymarg R (TZPS.primorial D) j y t) ^ 2 / (∏ i : Fin K, (totient2 (t i) : ℝ)) ≤
    (3 / 2 : ℝ) * D2_diag R (TZPS.primorial D) j y := by
  set W := TZPS.primorial D
  have h2W : 2 ∣ W := (primorial_props (by omega)).2.2
  have hinv_expand : ∀ n ∈ CoordSqf R W,
      (1 : ℝ) / (totient2 n : ℝ) =
        ∑ c ∈ n.divisors, (1 : ℝ) / (((n / c).totient : ℝ) * (c.totient : ℝ) * (totient2 c : ℝ)) := by
    intro n hn
    have hn' := mem_CoordSqf_iff.mp hn
    have hodd : ∀ p ∈ n.primeFactors, 3 ≤ p := fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := fun h2 => hpp.not_dvd_one (hn'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (h2 ▸ h2W))
      have := hpp.two_le; omega
    have hsplit : ∀ c ∈ n.divisors, ((n.totient : ℝ)) = ((n / c).totient : ℝ) * (c.totient : ℝ) := fun c hc => by
      have hd := (Nat.mem_divisors.mp hc).1
      conv_lhs => rw [← Nat.div_mul_cancel hd]
      exact_mod_cast Nat.totient_mul (coprime_div_of_squarefree hn'.2.2.1 hd).symm
    have hprod : ∑ c ∈ n.divisors, (1 : ℝ) / (totient2 c : ℝ) = (n.totient : ℝ) / (totient2 n : ℝ) := by
      have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 3 ≤ p) →
          ∑ c ∈ (∏ p ∈ s, p).divisors, (1 : ℝ) / (totient2 c : ℝ) =
            ((∏ p ∈ s, p).totient : ℝ) / (totient2 (∏ p ∈ s, p) : ℝ) := fun s => by
        induction s using Finset.induction_on with
        | empty => intro _; simp [totient2_one]
        | @insert p s hps ih =>
          intro hs
          have hp := hs p (Finset.mem_insert_self p s)
          have hs' : ∀ r ∈ s, r.Prime ∧ 3 ≤ r := fun r hr => hs r (Finset.mem_insert_of_mem hr)
          set m := ∏ r ∈ s, r
          have hm_pos : 0 < m := Finset.prod_pos fun r hr => (hs' r hr).1.pos
          have hcop : Nat.Coprime p m := Nat.Coprime.prod_right fun r hr =>
            (Nat.coprime_primes hp.1 (hs' r hr).1).mpr (fun h => hps (h ▸ hr))
          obtain ⟨hdiv, hinj⟩ := divisors_mul_coprime_cdm hp.1.pos hm_pos hcop
          rw [Finset.prod_insert hps, hdiv, Finset.sum_image hinj, Finset.sum_product]
          have hfac : ∀ c₁ ∈ p.divisors, ∀ c₂ ∈ m.divisors,
              (1 : ℝ) / (totient2 (c₁ * c₂) : ℝ) = ((1 : ℝ) / (totient2 c₁ : ℝ)) * ((1 : ℝ) / (totient2 c₂ : ℝ)) := fun c₁ hc1 c₂ hc2 => by
            have d1 := (Nat.mem_divisors.mp hc1).1
            have d2 := (Nat.mem_divisors.mp hc2).1
            rw [totient2_mul_coprime ((hcop.coprime_dvd_left d1).coprime_dvd_right d2)
              (Nat.pos_of_dvd_of_pos d1 hp.1.pos).ne' (Nat.pos_of_dvd_of_pos d2 hm_pos).ne', Nat.cast_mul, one_div_mul_one_div]
          rw [Finset.sum_congr rfl fun c₁ hc1 => (Finset.sum_congr rfl fun c₂ hc2 => hfac c₁ hc1 c₂ hc2).trans (Finset.mul_sum _ _ _).symm,
            ← Finset.sum_mul, ih hs', Nat.totient_mul hcop, totient2_mul_coprime hcop hp.1.ne_zero hm_pos.ne',
            Nat.cast_mul, Nat.cast_mul, hp.1.divisors, Finset.sum_pair hp.1.ne_one.symm, totient2_one, totient2_prime hp.1, Nat.totient_prime hp.1]
          have hp2 := hp.2
          have hne : ((p - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show p - 2 ≠ 0 by omega)
          have hadd : ((p - 2 : ℕ) : ℝ) + 1 = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show p - 2 + 1 = p - 1 by omega)
          have hm0 : (totient2 m : ℝ) ≠ 0 := by
            unfold totient2
            exact_mod_cast (Finset.prod_pos fun q hq => by
              obtain ⟨r, hr, hqr⟩ := (Nat.prime_of_mem_primeFactors hq).prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hq)
              rw [(Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) (hs' r hr).1).mp hqr]
              have := (hs' r hr).2; omega).ne'
          rw [Nat.cast_one, div_one]
          field_simp [hne, hm0]; rw [← hadd]
      conv_lhs => rw [squarefree_eq_prod_primeFactors hn'.2.2.1]
      conv_rhs => rw [squarefree_eq_prod_primeFactors hn'.2.2.1]
      exact hgen n.primeFactors fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hodd p hp⟩
    have hphi_ne : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn'.1).ne'
    calc
      (1 : ℝ) / (totient2 n : ℝ) = (1 / (n.totient : ℝ)) * ((n.totient : ℝ) / (totient2 n : ℝ)) := by field_simp [hphi_ne]
      _ = (1 / (n.totient : ℝ)) * ∑ c ∈ n.divisors, (1 : ℝ) / (totient2 c : ℝ) := by rw [hprod]
      _ = ∑ c ∈ n.divisors, (1 : ℝ) / (((n / c).totient : ℝ) * (c.totient : ℝ) * (totient2 c : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [one_div_mul_one_div, hsplit c hc]
  let Tj := (TupleBox K R W).filter (fun t => t j = 1)
  let CBox := Fintype.piFinset fun i : Fin K => if i ≠ j then CoordSqf R W else {1}
  let Pairs := Tj.sigma fun t => Fintype.piFinset fun i : Fin K => (t i).divisors
  let enc : (Σ _ : Fin K → ℕ, Fin K → ℕ) → (Fin K → ℕ) × (Fin K → ℕ) := fun x => (fun i => x.1 i / x.2 i, x.2)
  have henc_inj : ∀ x ∈ Pairs, ∀ z ∈ Pairs, enc x = enc z → x = z := by
    rintro ⟨t₁, c₁⟩ hx ⟨t₂, c₂⟩ hz heq
    have hc : c₁ = c₂ := congrArg Prod.snd heq
    subst hc
    have hfst := congrArg Prod.fst heq
    have ht : t₁ = t₂ := funext fun i => by
      have d1 := (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hx).2 i)).1
      have d2 := (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hz).2 i)).1
      have hdiv_eq : t₁ i / c₁ i = t₂ i / c₁ i := congrFun hfst i
      exact (Nat.div_mul_cancel d1).symm.trans ((congrArg (· * c₁ i) hdiv_eq).trans (Nat.div_mul_cancel d2))
    subst ht; rfl
  have henc_mem : ∀ x ∈ Pairs, enc x ∈ Tj ×ˢ CBox := by
    rintro ⟨t, c⟩ hx
    have ht := (Finset.mem_sigma.mp hx).1
    have htf := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
    have ht' := mem_SqfTupleBox_iff.mp htf.1
    have htj : t j = 1 := (Finset.mem_filter.mp ht).2
    have hdiv : ∀ i, c i ∣ t i := fun i => (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hx).2 i)).1
    have hcj : c j = 1 := Nat.dvd_one.mp (htj ▸ hdiv j)
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_SqfTupleBox_iff.mpr fun i => ?_, ?_, ?_⟩, ?_⟩,
      Fintype.mem_piFinset.mpr fun i => ?_⟩
    · have hd := Nat.div_dvd_of_dvd (hdiv i)
      exact ⟨Nat.div_pos (Nat.le_of_dvd (ht' i).1 (hdiv i)) (Nat.pos_of_dvd_of_pos (hdiv i) (ht' i).1),
        (Nat.div_le_self _ _).trans (ht' i).2.1, squarefree_of_dvd (ht' i).2.2.1 hd, (ht' i).2.2.2.coprime_dvd_left hd⟩
    · exact squarefree_of_dvd htf.2.1 (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Nat.div_dvd_of_dvd (hdiv i))
    · exact (Nat.le_of_dvd (Finset.prod_pos fun i _ => (ht' i).1)
        (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Nat.div_dvd_of_dvd (hdiv i))).trans htf.2.2
    · dsimp [enc]; rw [htj, hcj]
    · by_cases hij : i = j
      · subst hij; simp [enc, hcj]
      · simp only [enc, hij, ne_eq, not_false_eq_true, ↓reduceIte]
        exact mem_CoordSqf_iff.mpr ⟨Nat.pos_of_dvd_of_pos (hdiv i) (ht' i).1,
          (Nat.le_of_dvd (ht' i).1 (hdiv i)).trans (ht' i).2.1,
          squarefree_of_dvd (ht' i).2.2.1 (hdiv i), (ht' i).2.2.2.coprime_dvd_left (hdiv i)⟩
  have h1 : ∑ t ∈ Tj, (Ymarg R W j y t) ^ 2 / (∏ i : Fin K, (totient2 (t i) : ℝ)) ≤
      D2_diag R W j y * ∑ c ∈ CBox, ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) / (totient2 (c i) : ℝ) := by
    have hexp : ∑ t ∈ Tj, (Ymarg R W j y t) ^ 2 / (∏ i : Fin K, (totient2 (t i) : ℝ)) =
        ∑ x ∈ Pairs, (Ymarg R W j y x.1) ^ 2 / (∏ i : Fin K, ((x.1 i / x.2 i).totient : ℝ)) *
          ∏ i : Fin K, (1 : ℝ) / ((x.2 i).totient : ℝ) / (totient2 (x.2 i) : ℝ) := by
      rw [show ∑ x ∈ Pairs, (Ymarg R W j y x.1) ^ 2 / (∏ i : Fin K, ((x.1 i / x.2 i).totient : ℝ)) *
            ∏ i : Fin K, (1 : ℝ) / ((x.2 i).totient : ℝ) / (totient2 (x.2 i) : ℝ) =
          ∑ t ∈ Tj, ∑ c ∈ Fintype.piFinset (fun i : Fin K => (t i).divisors),
            (Ymarg R W j y t) ^ 2 / (∏ i : Fin K, ((t i / c i).totient : ℝ)) *
              ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) / (totient2 (c i) : ℝ) from Finset.sum_sigma _ _ _]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      rw [div_eq_mul_one_div, ← Finset.prod_const_one (s := (Finset.univ : Finset (Fin K))), ← Finset.prod_div_distrib,
        Finset.prod_congr rfl fun i _ => hinv_expand (t i) (mem_CoordSqf_iff.mpr (ht' i)),
        Finset.prod_univ_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hp : (∏ i : Fin K, (1 : ℝ) / (((t i / c i).totient : ℝ) * ((c i).totient : ℝ) * (totient2 (c i) : ℝ))) =
          (1 / ∏ i : Fin K, ((t i / c i).totient : ℝ)) * ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) / (totient2 (c i) : ℝ) := by
        rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin K))), ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by ring
      exact (congrArg ((Ymarg R W j y t) ^ 2 * ·) hp).trans (by simp only [Finset.prod_const_one, one_mul]; ring)
    rw [hexp]; unfold D2_diag; rw [Finset.sum_mul_sum]
    have hpt : ∀ x ∈ Pairs,
        (Ymarg R W j y x.1) ^ 2 / (∏ i : Fin K, ((x.1 i / x.2 i).totient : ℝ)) *
          ∏ i : Fin K, (1 : ℝ) / ((x.2 i).totient : ℝ) / (totient2 (x.2 i) : ℝ) ≤
        (Ymarg R W j y (enc x).1) ^ 2 / (∏ i : Fin K, (((enc x).1 i).totient : ℝ)) *
          ∏ i : Fin K, (1 : ℝ) / (((enc x).2 i).totient : ℝ) / (totient2 ((enc x).2 i) : ℝ) := by
      rintro ⟨t, c⟩ hx
      have ht := (Finset.mem_sigma.mp hx).1
      have ht' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      have hdiv : ∀ i, c i ∣ t i := fun i => (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hx).2 i)).1
      have hcj : c j = 1 := Nat.dvd_one.mp ((Finset.mem_filter.mp ht).2 ▸ hdiv j)
      have hteq : t = fun i => (t i / c i) * c i := funext fun i => (Nat.div_mul_cancel (hdiv i)).symm
      have hYle : Ymarg R W j y t ≤ Ymarg R W j y (fun i => t i / c i) := by
        conv_lhs => rw [hteq]
        exact Ymarg_mul_le_pub j y hy_dec _ _ (fun i => Nat.pos_of_dvd_of_pos (hdiv i) (ht' i).1) hcj
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Ymarg_nonneg_pub j y hy_nn t) hYle 2)
        (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
        (Finset.prod_nonneg fun _ _ => by positivity)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_image (f := fun z : (Fin K → ℕ) × (Fin K → ℕ) =>
      (Ymarg R W j y z.1) ^ 2 / (∏ i : Fin K, ((z.1 i).totient : ℝ)) *
        ∏ i : Fin K, (1 : ℝ) / ((z.2 i).totient : ℝ) / (totient2 (z.2 i) : ℝ)) henc_inj, ← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; exact henc_mem x hx) fun _ _ _ =>
      mul_nonneg (div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
        (Finset.prod_nonneg fun _ _ => by positivity)
  have h1d : ∑ c ∈ CoordSqf R W, (1 : ℝ) / (c.totient : ℝ) / (totient2 c : ℝ) ≤ Real.exp (4 / (D : ℝ)) := by
    have hpt : ∀ c ∈ CoordSqf R W, (1 : ℝ) / (c.totient : ℝ) / (totient2 c : ℝ) ≤
        (2 : ℝ) ^ c.primeFactors.card / ((c.totient : ℝ) ^ 2) := fun c hc => by
      have hc' := mem_CoordSqf_iff.mp hc
      have htot_le : (c.totient : ℝ) ≤ (2 : ℝ) ^ c.primeFactors.card * (totient2 c : ℝ) := by
        rw [squarefree_totient_eq_prod hc'.2.2.1, Nat.cast_prod, ← Finset.prod_const]
        have ht2 : (totient2 c : ℝ) = ∏ p ∈ c.primeFactors, ((p : ℝ) - 2) := by
          unfold totient2; rw [Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hgt := gt_D_of_mem_primeFactors_coprime hc'.2.2.2 hp
          exact_mod_cast (by omega : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2)
        rw [ht2, ← Finset.prod_mul_distrib]
        refine TZPS.prod_le_prod_nonneg (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
        have hgt : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_le_of_lt hD10 (gt_D_of_mem_primeFactors_coprime hc'.2.2.2 hp))
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
        linarith
      have hphi_pos : (0 : ℝ) < (c.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hc'.1
      have ht2_pos : (0 : ℝ) < (totient2 c : ℝ) := by
        unfold totient2
        exact_mod_cast Finset.prod_pos fun p hp => by have := gt_D_of_mem_primeFactors_coprime hc'.2.2.2 hp; omega
      rw [div_div, div_le_div_iff₀ (mul_pos hphi_pos ht2_pos) (sq_pos_of_pos hphi_pos)]
      nlinarith
    set P := (Finset.Icc (D + 1) R).filter Nat.Prime
    have hmaps : ∀ c ∈ CoordSqf R W, c.primeFactors ∈ P.powerset := fun c hc => by
      have hc' := mem_CoordSqf_iff.mp hc
      exact Finset.mem_powerset.mpr fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨gt_D_of_mem_primeFactors_coprime hc'.2.2.2 hp, (Nat.le_of_dvd hc'.1 (Nat.dvd_of_mem_primeFactors hp)).trans hc'.2.1⟩,
        Nat.prime_of_mem_primeFactors hp⟩
    have hinj : ∀ c₁ ∈ CoordSqf R W, ∀ c₂ ∈ CoordSqf R W, c₁.primeFactors = c₂.primeFactors → c₁ = c₂ := fun c₁ h1 c₂ h2 heq => by
      rw [squarefree_eq_prod_primeFactors (mem_CoordSqf_iff.mp h1).2.2.1,
        squarefree_eq_prod_primeFactors (mem_CoordSqf_iff.mp h2).2.2.1, heq]
    have h2 : ∑ c ∈ CoordSqf R W, (2 : ℝ) ^ c.primeFactors.card / ((c.totient : ℝ) ^ 2) ≤
        ∏ p ∈ P, (1 + 2 / ((p : ℝ) - 1) ^ 2) := by
      have ht : ∀ c ∈ CoordSqf R W, (2 : ℝ) ^ c.primeFactors.card / ((c.totient : ℝ) ^ 2) =
          ∏ p ∈ c.primeFactors, (2 / ((p : ℝ) - 1) ^ 2) := fun c hc => by
        rw [squarefree_totient_eq_prod (mem_CoordSqf_iff.mp hc).2.2.1, Nat.cast_prod, ← Finset.prod_pow,
          ← Finset.prod_const, ← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
      rw [Finset.sum_congr rfl ht, ← Finset.sum_image (f := fun s : Finset ℕ => ∏ p ∈ s, (2 / ((p : ℝ) - 1) ^ 2)) hinj, prod_one_add_eq_sum_powerset]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs; exact hmaps c hc) fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
    have h3 : ∏ p ∈ P, (1 + 2 / ((p : ℝ) - 1) ^ 2) ≤ Real.exp (2 * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
      rw [Finset.mul_sum, Real.exp_sum]
      exact TZPS.prod_le_prod_nonneg (fun _ _ => by positivity) fun p _ => by
        rw [mul_one_div, add_comm]; exact Real.add_one_le_exp _
    have h4 : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 2 / (D : ℝ) := by
      have hsub : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ ∑ m ∈ Finset.Icc (D + 1) R, (1 : ℝ) / ((m : ℝ) - 1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).1) fun _ _ _ => by positivity
      have hpt' : ∀ m ∈ Finset.Icc (D + 1) R, (1 : ℝ) / ((m : ℝ) - 1) ^ 2 ≤ 1 / ((m : ℝ) - 2) - 1 / ((m : ℝ) - 1) := by
        intro m hm
        have hm11 : (11 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 11 ≤ m by have := (Finset.mem_Icc.mp hm).1; omega)
        have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
        have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
        rw [show 1 / ((m : ℝ) - 2) - 1 / ((m : ℝ) - 1) = 1 / (((m : ℝ) - 2) * ((m : ℝ) - 1)) from by field_simp [hm2, hm1]; ring]
        exact div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)
      have htel : ∑ m ∈ Finset.Icc (D + 1) R, (1 / ((m : ℝ) - 2) - 1 / ((m : ℝ) - 1)) ≤ 1 / ((D : ℝ) - 1) := by
        by_cases hDR : D + 1 ≤ R
        · have hrec : ∀ k : ℕ, ∑ m ∈ Finset.Icc (D + 1) (D + 1 + k), (1 / ((m : ℝ) - 2) - 1 / ((m : ℝ) - 1)) =
              1 / ((D : ℝ) - 1) - 1 / (((D + 1 + k : ℕ) : ℝ) - 1) := fun k => by
            induction k with
            | zero => simp; ring
            | succ k ih =>
              rw [show Finset.Icc (D + 1) (D + 1 + (k + 1)) = insert (D + 1 + k + 1) (Finset.Icc (D + 1) (D + 1 + k)) from by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
              push_cast; ring
          rw [show R = D + 1 + (R - (D + 1)) by omega, hrec]
          have hpos : (0 : ℝ) < (((D + 1 + (R - (D + 1)) : ℕ) : ℝ) - 1) := by
            have hDr : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
            push_cast; linarith
          linarith [div_pos one_pos hpos]
        · rw [Finset.Icc_eq_empty hDR, Finset.sum_empty]
          have hpos : (0 : ℝ) < (D : ℝ) - 1 := by
            have hDr : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
            linarith
          exact div_nonneg zero_le_one hpos.le
      have hDr : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
      exact hsub.trans ((Finset.sum_le_sum hpt').trans (htel.trans (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith)))
    exact (Finset.sum_le_sum hpt).trans (h2.trans (h3.trans (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left h4 zero_le_two).trans_eq (by ring)))))
  have hCBox : ∑ c ∈ CBox, ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) / (totient2 (c i) : ℝ) ≤ 3 / 2 := by
    rw [← Finset.prod_univ_sum (t := fun i : Fin K => if i ≠ j then CoordSqf R W else {1})
      (f := fun (_ : Fin K) (x : ℕ) => (1 : ℝ) / (x.totient : ℝ) / (totient2 x : ℝ))]
    have hprod : (∏ i : Fin K, ∑ x ∈ (if i ≠ j then CoordSqf R W else {1}),
          (1 : ℝ) / (x.totient : ℝ) / (totient2 x : ℝ)) ≤ Real.exp ((K : ℝ) * (4 / (D : ℝ))) := by
      refine (TZPS.prod_le_prod_nonneg (g := fun _ : Fin K => Real.exp (4 / (D : ℝ))) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun i _ => ?_).trans_eq ?_
      · by_cases hij : i = j
        · subst hij; simp only [ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_singleton, Nat.totient_one, totient2_one, Nat.cast_one, div_one]
          exact Real.one_le_exp (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg (α := ℝ) D))
        · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]; exact h1d
      · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have harg : (K : ℝ) * (4 / (D : ℝ)) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ hDpos (by norm_num)]
      have : (16 : ℝ) * (K : ℝ) ≤ (D : ℝ) := by exact_mod_cast hKD
      linarith
    have hexp : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
      have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
      rw [Real.exp_neg] at h
      have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
      have hm := mul_le_mul_of_nonneg_right h hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hm
      linarith
    exact hprod.trans ((Real.exp_le_exp.mpr harg).trans hexp)
  have hD2_nn : 0 ≤ D2_diag R W j y :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  exact h1.trans ((mul_le_mul_of_nonneg_left hCBox hD2_nn).trans_eq (mul_comm _ _))

set_option maxHeartbeats 1600000 in
/-- Unified divisor-moment bound covering both `cLcm` (`ψ = id, κ = φ, C_diag = 1`) and
`cPhi` (`ψ = φ, κ = totient2, C_diag = 3 / 2`). -/
private lemma abstract_selberg_div_bound {K R D : ℕ} {ψ κ : ℕ → ℝ} {C_z C_diag : ℝ}
    (hR : 1 ≤ R) (hD10 : 10 ≤ D) (hKD : 32 * (K * K) + 16 * K ≤ D)
    (hCz : 0 ≤ C_z) (hCdiag : 0 ≤ C_diag)
    (hψ1 : ψ 1 = 1) (hκ1 : κ 1 = 1)
    (hψ_pos : ∀ n, 1 ≤ n → Squarefree n → Nat.Coprime n (TZPS.primorial D) → 0 < ψ n)
    (hκ_pos : ∀ n, 1 ≤ n → Squarefree n → Nat.Coprime n (TZPS.primorial D) → 0 < κ n)
    (hκ_mul : ∀ a b, Squarefree a → Squarefree b → Nat.Coprime a (TZPS.primorial D) → Nat.Coprime b (TZPS.primorial D) →
      Nat.Coprime a b → κ (a * b) = κ a * κ b)
    (hκ_half : ∀ p, p.Prime → D < p → ((p.totient : ℝ)) / 2 ≤ κ p)
    (hψ_lcm : ∀ a b, 1 ≤ a → 1 ≤ b → Squarefree a → Squarefree b →
      Nat.Coprime a (TZPS.primorial D) → Nat.Coprime b (TZPS.primorial D) →
      (1 : ℝ) / ψ (Nat.lcm a b) = (1 / ψ a) * (1 / ψ b) * ∑ g ∈ (Nat.gcd a b).divisors, κ g)
    (j : Fin K) (y lam : (Fin K → ℕ) → ℝ)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    (hT_bd : ∀ s ∈ (TupleBox K R (TZPS.primorial D)).filter (fun s => s j = 1),
      |∑ d ∈ (TupleBox K R (TZPS.primorial D)).filter (fun d => d j = 1 ∧ ∀ i : Fin K, s i ∣ d i),
        lam d / (∏ i : Fin K, ψ (d i))| ≤ C_z * Ymarg R (TZPS.primorial D) j y s / (∏ i : Fin K, κ (s i)))
    (hdiag_bd : ∑ t ∈ (TupleBox K R (TZPS.primorial D)).filter (fun t => t j = 1),
      (Ymarg R (TZPS.primorial D) j y t) ^ 2 / (∏ i : Fin K, κ (t i)) ≤ C_diag * D2_diag R (TZPS.primorial D) j y)
    {qt : Fin K → ℕ} (hqt : qt ∈ QTuple K (R ^ 2) (TZPS.primorial D) j) :
    |∑ d ∈ (TupleBox K R (TZPS.primorial D)).filter (fun d => d j = 1),
      ∑ e ∈ (TupleBox K R (TZPS.primorial D)).filter (fun e => e j = 1),
        if (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) ∧ (∀ i : Fin K, qt i ∣ Nat.lcm (d i) (e i)) then
          lam d * lam e / (∏ i : Fin K, ψ (Nat.lcm (d i) (e i)))
        else 0| ≤
      2 * C_diag * C_z ^ 2 * (16 : ℝ) ^ (∏ i : Fin K, qt i).primeFactors.card /
        ((∏ i : Fin K, qt i).totient : ℝ) * D2_diag R (TZPS.primorial D) j y := by
  classical
  set W := TZPS.primorial D
  set Tj := (TupleBox K R W).filter (fun d => d j = 1)
  have hqt_f := Finset.mem_filter.mp (Finset.mem_filter.mp hqt).1
  have hqt' := mem_SqfTupleBox_iff.mp hqt_f.1
  have hqt_j : qt j = 1 := (Finset.mem_filter.mp hqt).2
  set qall := ∏ i : Fin K, qt i
  have hqall_sq : Squarefree qall := hqt_f.2.1
  have hqall_pos : 1 ≤ qall := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => (hqt' i).1)
  have hqall_cop : Nat.Coprime qall W := Nat.Coprime.prod_left fun i _ => (hqt' i).2.2.2
  let UBox := Fintype.piFinset fun i : Fin K => (qt i).divisors
  let MBox := Fintype.piFinset fun _ : Fin K × Fin K => CoordSqf R W
  let sdOf : (Fin K → ℕ) → (Fin K × Fin K → ℕ) → Fin K → ℕ :=
    fun u M i => Nat.lcm (u i) (Finset.univ.lcm fun c : Fin K => M (i, c))
  let seOf : (Fin K → ℕ) → (Fin K × Fin K → ℕ) → Fin K → ℕ :=
    fun v M c => Nat.lcm (v c) (Finset.univ.lcm fun r : Fin K => M (r, c))
  let wMat : (Fin K × Fin K → ℕ) → ℝ :=
    fun M => ∏ rc : Fin K × Fin K, if rc.1 = rc.2 then κ (M rc) else (ArithmeticFunction.moebius (M rc) : ℝ)
  let sgnUV : (Fin K → ℕ) → (Fin K → ℕ) → ℝ :=
    fun u v => ∏ i : Fin K, (-1 : ℝ) ^ (Nat.gcd (u i) (v i)).primeFactors.card
  let Tsum : (Fin K → ℕ) → ℝ :=
    fun s => ∑ d ∈ Tj.filter (fun d => ∀ i : Fin K, s i ∣ d i), lam d / (∏ i : Fin K, ψ (d i))
  let UV := (UBox ×ˢ UBox).filter (fun uv => ∀ i : Fin K, Nat.lcm (uv.1 i) (uv.2 i) = qt i)
  have hexpand_term : ∀ d ∈ Tj, ∀ e ∈ Tj,
      (if (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) ∧ (∀ i : Fin K, qt i ∣ Nat.lcm (d i) (e i)) then
        lam d * lam e / (∏ i : Fin K, ψ (Nat.lcm (d i) (e i)))
      else 0) =
      ∑ uv ∈ UV, ∑ M ∈ MBox,
        if (∀ i : Fin K, sdOf uv.1 M i ∣ d i) ∧ (∀ c : Fin K, seOf uv.2 M c ∣ e c) then
          sgnUV uv.1 uv.2 * wMat M * (lam d / (∏ i : Fin K, ψ (d i))) * (lam e / (∏ c : Fin K, ψ (e c)))
        else 0 := by
    intro d hd e he
    have hd' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    have he' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    have hqt_ind : (if ∀ i : Fin K, qt i ∣ Nat.lcm (d i) (e i) then (1 : ℝ) else 0) =
        ∑ uv ∈ UV, if (∀ i, uv.1 i ∣ d i) ∧ (∀ i, uv.2 i ∣ e i) then sgnUV uv.1 uv.2 else 0 := by
      have hqt_prod : ∀ i : Fin K,
          (if qt i ∣ Nat.lcm (d i) (e i) then (1 : ℝ) else 0) =
            ∑ x ∈ (qt i).divisors ×ˢ (qt i).divisors,
              if Nat.lcm x.1 x.2 = qt i ∧ x.1 ∣ d i ∧ x.2 ∣ e i then (-1 : ℝ) ^ (Nat.gcd x.1 x.2).primeFactors.card else 0 :=
        fun i => by rw [ind_dvd_lcm_eq_sum (hqt' i).2.2.1, Finset.sum_product]
      have hp' : (if ∀ i : Fin K, qt i ∣ Nat.lcm (d i) (e i) then (1 : ℝ) else 0) =
          ∏ i : Fin K, if qt i ∣ Nat.lcm (d i) (e i) then (1 : ℝ) else 0 := by
        by_cases hall : ∀ i : Fin K, qt i ∣ Nat.lcm (d i) (e i)
        · simp [hall]
        · rw [if_neg hall]; push Not at hall; obtain ⟨i, hi⟩ := hall
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
      rw [hp', Finset.prod_congr rfl fun i _ => hqt_prod i, Finset.prod_univ_sum]
      let pairEquiv : (Fin K → ℕ × ℕ) ≃ (Fin K → ℕ) × (Fin K → ℕ) :=
        ⟨fun f => (fun i => (f i).1, fun i => (f i).2), fun uv i => (uv.1 i, uv.2 i),
          fun _ => rfl, fun _ => rfl⟩
      rw [Finset.sum_filter]
      refine Finset.sum_bij (fun f _ => pairEquiv f) ?_ ?_ ?_ ?_
      · intro f hf
        have hf' := Fintype.mem_piFinset.mp hf
        exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => (Finset.mem_product.mp (hf' i)).1,
          Fintype.mem_piFinset.mpr fun i => (Finset.mem_product.mp (hf' i)).2⟩
      · intro f₁ _ f₂ _ h; exact pairEquiv.injective h
      · rintro ⟨u, v⟩ huv
        refine ⟨pairEquiv.symm (u, v), Fintype.mem_piFinset.mpr fun i => Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mp (Finset.mem_product.mp huv).1 i,
           Fintype.mem_piFinset.mp (Finset.mem_product.mp huv).2 i⟩, rfl⟩
      · intro f _
        by_cases h : ∀ i : Fin K, Nat.lcm (f i).1 (f i).2 = qt i ∧ (f i).1 ∣ d i ∧ (f i).2 ∣ e i
        · rw [Finset.prod_congr rfl fun i _ => ite_eq_left (h i)]
          have h1 : ∀ i : Fin K, Nat.lcm (f i).1 (f i).2 = qt i := fun i => (h i).1
          have h2 : (∀ i : Fin K, (f i).1 ∣ d i) ∧ (∀ i : Fin K, (f i).2 ∣ e i) := ⟨fun i => (h i).2.1, fun i => (h i).2.2⟩
          simp only [pairEquiv, sgnUV, Equiv.coe_fn_mk, h1, h2, implies_true, and_self, ↓reduceIte]
        · push Not at h; obtain ⟨i, hi⟩ := h
          have hz : ∏ k : Fin K, (if Nat.lcm (f k).1 (f k).2 = qt k ∧ (f k).1 ∣ d k ∧ (f k).2 ∣ e k then
              (-1 : ℝ) ^ (Nat.gcd (f k).1 (f k).2).primeFactors.card else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun hc => hi hc.1 hc.2.1 hc.2.2)
          rw [hz]; split_ifs with h1 h2
          · exfalso; exact hi (h1 i) (h2.1 i) (h2.2 i)
          · rfl
          · rfl
    have hM_ind : (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          (1 : ℝ) / (∏ i : Fin K, ψ (Nat.lcm (d i) (e i))) else 0) =
        ((1 : ℝ) / (∏ i : Fin K, ψ (d i))) * ((1 : ℝ) / (∏ c : Fin K, ψ (e c))) *
          ∑ M ∈ MBox, if ∀ rc : Fin K × Fin K, M rc ∣ d rc.1 ∧ M rc ∣ e rc.2 then wMat M else 0 := by
      have hcoord : ∀ rc : Fin K × Fin K,
          (∑ g ∈ CoordSqf R W, if g ∣ d rc.1 ∧ g ∣ e rc.2 then
              (if rc.1 = rc.2 then κ g else (ArithmeticFunction.moebius g : ℝ)) else 0) =
          if rc.1 = rc.2 then ∑ g ∈ (Nat.gcd (d rc.1) (e rc.1)).divisors, κ g
          else if Nat.Coprime (d rc.1) (e rc.2) then 1 else 0 := by
        rintro ⟨r, c⟩
        rw [← Finset.sum_filter]
        have hfeq : (CoordSqf R W).filter (fun g => g ∣ d r ∧ g ∣ e c) = (Nat.gcd (d r) (e c)).divisors := by
          ext g; simp only [Finset.mem_filter, mem_CoordSqf_iff, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq]
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left _ (hd' r).1).ne'⟩
          · rintro ⟨⟨h1, h2⟩, _⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (hd' r).1, (Nat.le_of_dvd (hd' r).1 h1).trans (hd' r).2.1,
              squarefree_of_dvd (hd' r).2.2.1 h1, (hd' r).2.2.2.coprime_dvd_left h1⟩, h1, h2⟩
        by_cases hrc : r = c
        · subst hrc; simp [hfeq]
        · simp only [hrc, ↓reduceIte, hfeq, sum_divisors_moebius_real (Nat.gcd_pos_of_pos_left _ (hd' r).1), Nat.Coprime]
      have hprod : ∑ M ∈ MBox, (if ∀ rc : Fin K × Fin K, M rc ∣ d rc.1 ∧ M rc ∣ e rc.2 then wMat M else 0) =
          ∏ rc : Fin K × Fin K, ∑ g ∈ CoordSqf R W, if g ∣ d rc.1 ∧ g ∣ e rc.2 then
            (if rc.1 = rc.2 then κ g else (ArithmeticFunction.moebius g : ℝ)) else 0 := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        by_cases h : ∀ rc : Fin K × Fin K, M rc ∣ d rc.1 ∧ M rc ∣ e rc.2
        · rw [if_pos h]; exact Finset.prod_congr rfl fun rc _ => (if_pos (h rc)).symm
        · rw [ite_eq_right h]; push Not at h; obtain ⟨rc, hrc⟩ := h
          exact (Finset.prod_eq_zero (Finset.mem_univ rc) (ite_eq_right fun hc => hrc hc.1 hc.2)).symm
      rw [hprod, Finset.prod_congr rfl fun rc _ => hcoord rc,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun rc : Fin K × Fin K => rc.1 = rc.2)]
      have hdiag : ∏ rc ∈ Finset.univ.filter (fun rc : Fin K × Fin K => rc.1 = rc.2),
            (if rc.1 = rc.2 then ∑ g ∈ (Nat.gcd (d rc.1) (e rc.1)).divisors, κ g
              else if Nat.Coprime (d rc.1) (e rc.2) then 1 else 0) =
          ∏ i : Fin K, ∑ g ∈ (Nat.gcd (d i) (e i)).divisors, κ g := by
        refine Finset.prod_bij (fun rc _ => rc.1) (fun _ _ => Finset.mem_univ _)
          (fun ⟨r₁, c₁⟩ h1 ⟨r₂, c₂⟩ h2 h => Prod.ext h (by
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; dsimp at h e1 e2; rw [← e1, ← e2, h]))
          (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun ⟨r, c⟩ h => by have he : r = c := (Finset.mem_filter.mp h).2; subst he; simp)
      have hoff : ∏ rc ∈ Finset.univ.filter (fun rc : Fin K × Fin K => ¬ rc.1 = rc.2),
            (if rc.1 = rc.2 then ∑ g ∈ (Nat.gcd (d rc.1) (e rc.1)).divisors, κ g
              else if Nat.Coprime (d rc.1) (e rc.2) then 1 else 0) =
          if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then 1 else 0 := by
        by_cases hcop : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
        · rw [if_pos hcop]; exact Finset.prod_eq_one fun ⟨r, c⟩ h => by
            have hne : r ≠ c := (Finset.mem_filter.mp h).2; simp [hne, hcop r c hne]
        · rw [if_neg hcop]; push Not at hcop; obtain ⟨u, v, huv, hnc⟩ := hcop
          exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩) (by simp [huv, hnc])
      rw [hdiag, hoff]
      have hlcm_prod : (1 : ℝ) / (∏ i : Fin K, ψ (Nat.lcm (d i) (e i))) =
          ((1 : ℝ) / (∏ i : Fin K, ψ (d i))) * ((1 : ℝ) / (∏ c : Fin K, ψ (e c))) *
            ∏ i : Fin K, ∑ g ∈ (Nat.gcd (d i) (e i)).divisors, κ g := by
        have hp1 : ∀ f : Fin K → ℝ, (1 : ℝ) / ∏ i : Fin K, f i = ∏ i : Fin K, (1 / f i) := fun f => by
          rw [Finset.prod_div_distrib, Finset.prod_const_one]
        rw [hp1, hp1, hp1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ =>
          hψ_lcm (d i) (e i) (hd' i).1 (he' i).1 (hd' i).2.2.1 (he' i).2.2.1 (hd' i).2.2.2 (he' i).2.2.2
      by_cases hcop : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
      · rw [ite_eq_left hcop, ite_eq_left hcop, mul_one, hlcm_prod]
      · rw [ite_eq_right hcop, ite_eq_right hcop, mul_zero, mul_zero]
    have hsplit_lhs : (if (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) ∧ (∀ i : Fin K, qt i ∣ Nat.lcm (d i) (e i)) then
          lam d * lam e / (∏ i : Fin K, ψ (Nat.lcm (d i) (e i))) else 0) =
        lam d * lam e * (if ∀ i : Fin K, qt i ∣ Nat.lcm (d i) (e i) then (1 : ℝ) else 0) *
          (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then (1 : ℝ) / (∏ i : Fin K, ψ (Nat.lcm (d i) (e i))) else 0) := by
      by_cases h1 : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
      · by_cases h2 : ∀ i : Fin K, qt i ∣ Nat.lcm (d i) (e i)
        · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2, ite_eq_left h1]; ring
        · rw [ite_eq_right fun h => h2 h.2, ite_eq_right h2, ite_eq_left h1]; ring
      · rw [ite_eq_right fun h => h1 h.1, ite_eq_right h1]; ring
    rw [hsplit_lhs, hqt_ind, hM_ind, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun uv _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    have hdiv_iff : ((∀ i, uv.1 i ∣ d i) ∧ (∀ i, uv.2 i ∣ e i)) ∧ (∀ rc : Fin K × Fin K, M rc ∣ d rc.1 ∧ M rc ∣ e rc.2) ↔
        (∀ i : Fin K, sdOf uv.1 M i ∣ d i) ∧ (∀ c : Fin K, seOf uv.2 M c ∣ e c) := by
      simp only [sdOf, seOf, Nat.lcm_dvd_iff, Finset.lcm_dvd_iff, Finset.mem_univ, forall_true_left]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun i => ⟨h1 i, fun c => (h3 (i, c)).1⟩, fun c => ⟨h2 c, fun r => (h3 (r, c)).2⟩⟩,
        fun ⟨h1, h2⟩ => ⟨⟨fun i => (h1 i).1, fun c => (h2 c).1⟩, fun ⟨r, c⟩ => ⟨(h1 r).2 c, (h2 c).2 r⟩⟩⟩
    by_cases hc : (∀ i : Fin K, sdOf uv.1 M i ∣ d i) ∧ (∀ c : Fin K, seOf uv.2 M c ∣ e c)
    · have hc' := hdiv_iff.mpr hc
      rw [if_pos hc'.1, if_pos hc'.2, if_pos hc]; ring
    · have hc' : ¬ (((∀ i, uv.1 i ∣ d i) ∧ (∀ i, uv.2 i ∣ e i)) ∧ (∀ rc, M rc ∣ d rc.1 ∧ M rc ∣ e rc.2)) :=
        fun h => hc (hdiv_iff.mp h)
      rw [ite_eq_right hc]
      by_cases h1 : (∀ i, uv.1 i ∣ d i) ∧ (∀ i, uv.2 i ∣ e i)
      · have h2 : ¬ ∀ rc, M rc ∣ d rc.1 ∧ M rc ∣ e rc.2 := fun h2 => hc' ⟨h1, h2⟩
        rw [ite_eq_left h1, ite_eq_right h2, mul_zero, mul_zero]
      · simp only [h1, ↓reduceIte, mul_zero, zero_mul]
  let Good := (UV ×ˢ MBox).filter fun x => sdOf x.1.1 x.2 ∈ Tj ∧ seOf x.1.2 x.2 ∈ Tj
  have hsum_eq : (∑ d ∈ Tj, ∑ e ∈ Tj,
        if (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) ∧ (∀ i : Fin K, qt i ∣ Nat.lcm (d i) (e i)) then
          lam d * lam e / (∏ i : Fin K, ψ (Nat.lcm (d i) (e i)))
        else 0) =
      ∑ x ∈ Good, sgnUV x.1.1 x.1.2 * wMat x.2 * Tsum (sdOf x.1.1 x.2) * Tsum (seOf x.1.2 x.2) := by
    rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hexpand_term d hd e he]
    have hsp1 : ∀ d e, (∑ uv ∈ UV, ∑ M ∈ MBox,
        if (∀ i : Fin K, sdOf uv.1 M i ∣ d i) ∧ (∀ c : Fin K, seOf uv.2 M c ∣ e c) then
          sgnUV uv.1 uv.2 * wMat M * (lam d / (∏ i : Fin K, ψ (d i))) * (lam e / (∏ c : Fin K, ψ (e c))) else 0) =
        ∑ x ∈ UV ×ˢ MBox,
          if (∀ i : Fin K, sdOf x.1.1 x.2 i ∣ d i) ∧ (∀ c : Fin K, seOf x.1.2 x.2 c ∣ e c) then
            sgnUV x.1.1 x.1.2 * wMat x.2 * (lam d / (∏ i : Fin K, ψ (d i))) * (lam e / (∏ c : Fin K, ψ (e c))) else 0 :=
      fun _ _ => by symm; exact Finset.sum_product _ _ _
    simp_rw [hsp1]
    rw [show (∑ d ∈ Tj, ∑ e ∈ Tj, ∑ x ∈ UV ×ˢ MBox,
        if (∀ i : Fin K, sdOf x.1.1 x.2 i ∣ d i) ∧ (∀ c : Fin K, seOf x.1.2 x.2 c ∣ e c) then
          sgnUV x.1.1 x.1.2 * wMat x.2 * (lam d / (∏ i : Fin K, ψ (d i))) * (lam e / (∏ c : Fin K, ψ (e c))) else 0) =
      ∑ de ∈ Tj ×ˢ Tj, ∑ x ∈ UV ×ˢ MBox,
        if (∀ i : Fin K, sdOf x.1.1 x.2 i ∣ de.1 i) ∧ (∀ c : Fin K, seOf x.1.2 x.2 c ∣ de.2 c) then
          sgnUV x.1.1 x.1.2 * wMat x.2 * (lam de.1 / (∏ i : Fin K, ψ (de.1 i))) * (lam de.2 / (∏ c : Fin K, ψ (de.2 c))) else 0 from by symm; exact Finset.sum_product _ _ _,
      Finset.sum_comm]
    have hinner : ∀ x ∈ UV ×ˢ MBox,
        (∑ de ∈ Tj ×ˢ Tj,
          if (∀ i : Fin K, sdOf x.1.1 x.2 i ∣ de.1 i) ∧ (∀ c : Fin K, seOf x.1.2 x.2 c ∣ de.2 c) then
            sgnUV x.1.1 x.1.2 * wMat x.2 * (lam de.1 / (∏ i : Fin K, ψ (de.1 i))) * (lam de.2 / (∏ c : Fin K, ψ (de.2 c)))
          else 0) =
        sgnUV x.1.1 x.1.2 * wMat x.2 * Tsum (sdOf x.1.1 x.2) * Tsum (seOf x.1.2 x.2) := fun ⟨⟨u, v⟩, M⟩ _ => by
      dsimp [Tsum]; rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product', ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun ⟨d, e⟩ _ => by ring
      ext ⟨d, e⟩; simp only [Finset.mem_filter, Finset.mem_product]; tauto
    rw [Finset.sum_congr rfl hinner]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨⟨u, v⟩, M⟩ hx hng => ?_
    have hnot : sdOf u M ∉ Tj ∨ seOf v M ∉ Tj := by
      simp only [Good, Finset.mem_filter, hx, true_and, not_and_or] at hng; exact hng
    have hmem_of_dvd : ∀ s : Fin K → ℕ, (∀ i, 1 ≤ s i) → (∃ d ∈ Tj, ∀ i, s i ∣ d i) → s ∈ Tj := by
      rintro s hs1 ⟨d, hd, hsd⟩
      have hdf := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
      have hd' := mem_SqfTupleBox_iff.mp hdf.1
      have hprod_dvd : (∏ i : Fin K, s i) ∣ ∏ i : Fin K, d i := Finset.prod_dvd_prod_of_dvd s d fun i _ => hsd i
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_SqfTupleBox_iff.mpr fun i =>
        ⟨hs1 i, (Nat.le_of_dvd (hd' i).1 (hsd i)).trans (hd' i).2.1,
          squarefree_of_dvd (hd' i).2.2.1 (hsd i), (hd' i).2.2.2.coprime_dvd_left (hsd i)⟩,
        squarefree_of_dvd hdf.2.1 hprod_dvd,
        (Nat.le_of_dvd (Finset.prod_pos fun i _ => (hd' i).1) hprod_dvd).trans hdf.2.2⟩,
        Nat.dvd_one.mp ((Finset.mem_filter.mp hd).2 ▸ hsd j)⟩
    have hsd1 : ∀ i, 1 ≤ sdOf u M i := fun i =>
      Nat.lcm_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1).1 i)).1 (hqt' i).1)
        (Nat.pos_of_ne_zero fun h0 => by
          obtain ⟨c, _, hc⟩ := Finset.lcm_eq_zero_iff.mp h0
          have hc0 : M (i, c) = 0 := hc
          have hc1 : 1 ≤ M (i, c) := (mem_CoordSqf_iff.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hx).2 (i, c))).1
          omega)
    have hse1 : ∀ c, 1 ≤ seOf v M c := fun c =>
      Nat.lcm_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1).2 c)).1 (hqt' c).1)
        (Nat.pos_of_ne_zero fun h0 => by
          obtain ⟨r, _, hr⟩ := Finset.lcm_eq_zero_iff.mp h0
          have hr0 : M (r, c) = 0 := hr
          have hr1 : 1 ≤ M (r, c) := (mem_CoordSqf_iff.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hx).2 (r, c))).1
          omega)
    rcases hnot with hnd | hne
    · have hemp : Tj.filter (fun d => ∀ i, sdOf u M i ∣ d i) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun d hd hall => hnd (hmem_of_dvd _ hsd1 ⟨d, hd, hall⟩)
      simp [Tsum, hemp]
    · have hemp : Tj.filter (fun e => ∀ c, seOf v M c ∣ e c) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun e he hall => hne (hmem_of_dvd _ hse1 ⟨e, he, hall⟩)
      simp [Tsum, hemp]
  -- Choose unique slot iOf p : Fin K with p ∣ qt (iOf p) for each p : qall.primeFactors
  have hi_ex : ∀ p : qall.primeFactors, ∃ i : Fin K, (p : ℕ) ∣ qt i := fun p => by
    have hpp := Nat.prime_of_mem_primeFactors p.2
    obtain ⟨i, _, hi⟩ := hpp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors p.2)
    exact ⟨i, hi⟩
  let iOf : qall.primeFactors → Fin K := fun p => Classical.choose (hi_ex p)
  have hiOf_dvd : ∀ p : qall.primeFactors, (p : ℕ) ∣ qt (iOf p) := fun p => Classical.choose_spec (hi_ex p)
  have hiOf_uniq : ∀ (p : qall.primeFactors) (i : Fin K), (p : ℕ) ∣ qt i → i = iOf p := fun p i hpi => by
    by_contra hne
    have hpp := Nat.prime_of_mem_primeFactors p.2
    have hpair : qt i * qt (iOf p) ∣ qall := by
      have h := Finset.prod_dvd_prod_of_subset {i, iOf p} Finset.univ qt (Finset.subset_univ _)
      rwa [Finset.prod_pair hne] at h
    exact hpp.not_isUnit (hqall_sq p ((mul_dvd_mul hpi (hiOf_dvd p)).trans hpair))
  let ValidLoc : qall.primeFactors → Finset (Fin 3 × Option (Fin K × Fin K)) := fun p =>
    let ip := iOf p
    ({((0 : Fin 3), none), (0, some (ip, ip)), (1, none), (1, some (ip, ip)), (2, none), (2, some (ip, ip))} : Finset _) ∪
    ((Finset.univ.erase ip).image (fun c => ((0 : Fin 3), some (ip, c)))) ∪
    ((Finset.univ.erase ip).image (fun r => ((1 : Fin 3), some (r, ip))))
  let locWt : (p : qall.primeFactors) → Fin 3 × Option (Fin K × Fin K) → ℝ := fun p α =>
    let ip := iOf p
    if α = (0, none) ∨ α = (0, some (ip, ip)) ∨ α = (1, none) ∨ α = (1, some (ip, ip)) ∨ α = (2, some (ip, ip))
    then 1 / κ p else 1 / (κ p) ^ 2
  let tOf : ((Fin K → ℕ) × (Fin K → ℕ)) × (Fin K × Fin K → ℕ) → Fin K → ℕ :=
    fun x i => x.2 (i, i) / Nat.gcd (x.2 (i, i)) qall
  let gOf : ((Fin K → ℕ) × (Fin K → ℕ)) × (Fin K × Fin K → ℕ) → Fin K × Fin K → ℕ :=
    fun x rc => if rc.1 ≠ rc.2 then x.2 rc / Nat.gcd (x.2 rc) qall else 1
  let locOf : ((Fin K → ℕ) × (Fin K → ℕ)) × (Fin K × Fin K → ℕ) → (qall.primeFactors → Fin 3 × Option (Fin K × Fin K)) :=
    fun x p =>
      let ip := iOf p
      let tag : Fin 3 := if (p : ℕ) ∣ x.1.1 ip then (if (p : ℕ) ∣ x.1.2 ip then 2 else 0) else 1
      let mat : Option (Fin K × Fin K) := if h : ∃ rc : Fin K × Fin K, (p : ℕ) ∣ x.2 rc then some (Classical.choose h) else none
      (tag, mat)
  let GBox := MBox.filter fun g => (∀ i : Fin K, g (i, i) = 1) ∧ Squarefree (∏ rc, g rc) ∧ ∏ rc, g rc ≤ R
  let LBox := Fintype.piFinset ValidLoc
  have huniq_M : ∀ x ∈ Good, ∀ (p : ℕ) (rc₁ rc₂ : Fin K × Fin K), p.Prime → p ∣ x.2 rc₁ → p ∣ x.2 rc₂ → rc₁ = rc₂ := by
    rintro ⟨⟨u, v⟩, M⟩ hx p ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hp h1 h2
    have hsd_sq := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2.1).1).2.1
    have hse_sq := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2.2).1).2.1
    have hd1 : p ∣ sdOf u M r₁ := h1.trans ((Finset.dvd_lcm (Finset.mem_univ c₁)).trans (Nat.dvd_lcm_right _ _))
    have hd2 : p ∣ sdOf u M r₂ := h2.trans ((Finset.dvd_lcm (Finset.mem_univ c₂)).trans (Nat.dvd_lcm_right _ _))
    have he1 : p ∣ seOf v M c₁ := h1.trans ((Finset.dvd_lcm (Finset.mem_univ r₁)).trans (Nat.dvd_lcm_right _ _))
    have he2 : p ∣ seOf v M c₂ := h2.trans ((Finset.dvd_lcm (Finset.mem_univ r₂)).trans (Nat.dvd_lcm_right _ _))
    have hr : r₁ = r₂ := by
      by_contra hne
      have hpair := Finset.prod_dvd_prod_of_subset {r₁, r₂} Finset.univ (sdOf u M) (Finset.subset_univ _)
      rw [Finset.prod_pair hne] at hpair
      exact hp.not_isUnit (hsd_sq p ((mul_dvd_mul hd1 hd2).trans hpair))
    have hc : c₁ = c₂ := by
      by_contra hne
      have hpair := Finset.prod_dvd_prod_of_subset {c₁, c₂} Finset.univ (seOf v M) (Finset.subset_univ _)
      rw [Finset.prod_pair hne] at hpair
      exact hp.not_isUnit (hse_sq p ((mul_dvd_mul he1 he2).trans hpair))
    exact Prod.ext hr hc
  have henc_mem : ∀ x ∈ Good, (tOf x, gOf x, locOf x) ∈ Tj ×ˢ (GBox ×ˢ LBox) := by
    rintro ⟨⟨u, v⟩, M⟩ hx
    have hxf := Finset.mem_filter.mp hx
    have huv := Finset.mem_filter.mp (Finset.mem_product.mp hxf.1).1
    have hM := Fintype.mem_piFinset.mp (Finset.mem_product.mp hxf.1).2
    have hsd_tj := hxf.2.1
    have hse_tj := hxf.2.2
    have hsd_f := Finset.mem_filter.mp (Finset.mem_filter.mp hsd_tj).1
    have hsd' := mem_SqfTupleBox_iff.mp hsd_f.1
    have hse_f := Finset.mem_filter.mp (Finset.mem_filter.mp hse_tj).1
    have htdvd : ∀ i, tOf ((u, v), M) i ∣ sdOf u M i := fun i =>
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans ((Finset.dvd_lcm (Finset.mem_univ i)).trans (Nat.dvd_lcm_right _ _))
    have ht1 : ∀ i, 1 ≤ tOf ((u, v), M) i := fun i =>
      Nat.div_pos (Nat.le_of_dvd (mem_CoordSqf_iff.mp (hM (i, i))).1 (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_left _ (mem_CoordSqf_iff.mp (hM (i, i))).1)
    have ht_mem : tOf ((u, v), M) ∈ Tj := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_SqfTupleBox_iff.mpr fun i => ⟨ht1 i, (Nat.le_of_dvd (hsd' i).1 (htdvd i)).trans (hsd' i).2.1,
        squarefree_of_dvd (hsd' i).2.2.1 (htdvd i), (hsd' i).2.2.2.coprime_dvd_left (htdvd i)⟩,
       squarefree_of_dvd hsd_f.2.1 (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => htdvd i),
       (Nat.le_of_dvd (Finset.prod_pos fun i _ => (hsd' i).1) (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => htdvd i)).trans hsd_f.2.2⟩,
      Nat.dvd_one.mp ((Finset.mem_filter.mp hsd_tj).2 ▸ htdvd j)⟩
    have hg_row_dvd : ∀ r : Fin K, (∏ c : Fin K, gOf ((u, v), M) (r, c)) ∣ sdOf u M r := fun r => by
      have hpair : ∀ c₁ c₂ : Fin K, c₁ ≠ c₂ → Nat.Coprime (gOf ((u, v), M) (r, c₁)) (gOf ((u, v), M) (r, c₂)) := fun c₁ c₂ hne =>
        Nat.coprime_of_dvd fun p hp h1 h2 => by
          by_cases hrc1 : r = c₁
          · simp [gOf, hrc1] at h1; exact hp.not_isUnit (h1 ▸ isUnit_one)
          · by_cases hrc2 : r = c₂
            · simp [gOf, hrc2] at h2; exact hp.not_isUnit (h2 ▸ isUnit_one)
            · simp only [gOf, hrc1, hrc2, ne_eq, not_false_eq_true, ↓reduceIte] at h1 h2
              exact hne (congrArg Prod.snd (huniq_M _ hx p (r, c₁) (r, c₂) hp
                (h1.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
                (h2.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))))
      have hgen : ∀ s : Finset (Fin K), (∏ c ∈ s, gOf ((u, v), M) (r, c)) ∣ sdOf u M r := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert c s hcs ih =>
          rw [Finset.prod_insert hcs]
          refine (Nat.Coprime.prod_right fun c' hc' => hpair c c' (fun h => hcs (h ▸ hc'))).mul_dvd_of_dvd_of_dvd ?_ ih
          dsimp only [gOf]; by_cases hrc : r ≠ c
          · rw [ite_eq_left hrc]; exact (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans ((Finset.dvd_lcm (Finset.mem_univ c)).trans (Nat.dvd_lcm_right _ _))
          · rw [ite_eq_right hrc]; exact one_dvd _
      exact hgen Finset.univ
    have hg_prod_dvd : (∏ rc : Fin K × Fin K, gOf ((u, v), M) rc) ∣ ∏ r : Fin K, sdOf u M r := by
      rw [Fintype.prod_prod_type]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun r _ => hg_row_dvd r
    have hg_mem : gOf ((u, v), M) ∈ GBox := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun rc => by
      dsimp only [gOf]; by_cases hrc : rc.1 ≠ rc.2
      · rw [ite_eq_left hrc]
        have hmc := mem_CoordSqf_iff.mp (hM rc)
        have hd := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (M rc) qall)
        exact mem_CoordSqf_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd hmc.1 (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hmc.1),
          (Nat.div_le_self _ _).trans hmc.2.1, squarefree_of_dvd hmc.2.2.1 hd, hmc.2.2.2.coprime_dvd_left hd⟩
      · rw [ite_eq_right hrc]
        exact mem_CoordSqf_iff.mpr ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left _⟩,
      fun i => by simp [gOf], squarefree_of_dvd hsd_f.2.1 hg_prod_dvd,
      (Nat.le_of_dvd (Finset.prod_pos fun i _ => (hsd' i).1) hg_prod_dvd).trans hsd_f.2.2⟩
    have hl_mem : locOf ((u, v), M) ∈ LBox := Fintype.mem_piFinset.mpr fun p => by
      have hpp := Nat.prime_of_mem_primeFactors p.2
      set ip := iOf p
      have hpip : (p : ℕ) ∣ u ip ∨ (p : ℕ) ∣ v ip := by
        have h1 : (p : ℕ) ∣ Nat.lcm (u ip) (v ip) := (huv.2 ip).symm ▸ hiOf_dvd p
        exact hpp.dvd_mul.mp (h1.trans (Nat.lcm_dvd_mul _ _))
      have hr_eq : ∀ r c : Fin K, (p : ℕ) ∣ u ip → (p : ℕ) ∣ M (r, c) → r = ip := fun r c hu hm => by
        by_contra hne
        have hpair := Finset.prod_dvd_prod_of_subset {r, ip} Finset.univ (sdOf u M) (Finset.subset_univ _)
        rw [Finset.prod_pair hne] at hpair
        exact hpp.not_isUnit (hsd_f.2.1 p ((mul_dvd_mul
          (hm.trans ((Finset.dvd_lcm (Finset.mem_univ c)).trans (Nat.dvd_lcm_right _ _)))
          (hu.trans (Nat.dvd_lcm_left _ _))).trans hpair))
      have hc_eq : ∀ r c : Fin K, (p : ℕ) ∣ v ip → (p : ℕ) ∣ M (r, c) → c = ip := fun r c hv hm => by
        by_contra hne
        have hpair := Finset.prod_dvd_prod_of_subset {c, ip} Finset.univ (seOf v M) (Finset.subset_univ _)
        rw [Finset.prod_pair hne] at hpair
        exact hpp.not_isUnit (hse_f.2.1 p ((mul_dvd_mul
          (hm.trans ((Finset.dvd_lcm (Finset.mem_univ r)).trans (Nat.dvd_lcm_right _ _)))
          (hv.trans (Nat.dvd_lcm_left _ _))).trans hpair))
      dsimp only [locOf, ValidLoc]
      by_cases hhex : ∃ rc : Fin K × Fin K, (p : ℕ) ∣ M rc
      · rw [dif_pos hhex]
        set rc := Classical.choose hhex
        have hrc : (p : ℕ) ∣ M rc := Classical.choose_spec hhex
        by_cases hu : (p : ℕ) ∣ u ip <;> by_cases hv : (p : ℕ) ∣ v ip
        · have heq : rc = (ip, ip) := Prod.ext (hr_eq rc.1 rc.2 hu hrc) (hc_eq rc.1 rc.2 hv hrc)
          simp [ip, hu, hv, heq]
        · have hr1 := hr_eq rc.1 rc.2 hu hrc
          by_cases hc1 : rc.2 = ip
          · have heq : rc = (ip, ip) := Prod.ext hr1 hc1; simp [ip, hu, hv, heq]
          · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
            left; right; refine ⟨rc.2, hc1, ?_⟩; dsimp only [ip] at hr1 ⊢
            rw [ite_eq_left hu, ite_eq_right hv]; exact Prod.ext rfl (congrArg some (Prod.ext hr1.symm rfl))
        · have hc1 := hc_eq rc.1 rc.2 hv hrc
          by_cases hr1 : rc.1 = ip
          · have heq : rc = (ip, ip) := Prod.ext hr1 hc1; simp [ip, hu, hv, heq]
          · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
            right; refine ⟨rc.1, hr1, ?_⟩; dsimp only [ip] at hc1 ⊢
            rw [ite_eq_right hu]; exact Prod.ext rfl (congrArg some (Prod.ext rfl hc1.symm))
        · rcases hpip with h | h <;> contradiction
      · rw [dif_neg hhex]
        by_cases hu : (p : ℕ) ∣ u ip <;> by_cases hv : (p : ℕ) ∣ v ip <;> simp [ip, hu, hv]
    exact Finset.mem_product.mpr ⟨ht_mem, Finset.mem_product.mpr ⟨hg_mem, hl_mem⟩⟩
  have henc_inj : ∀ x ∈ Good, ∀ z ∈ Good, (tOf x, gOf x, locOf x) = (tOf z, gOf z, locOf z) → x = z := by
    rintro ⟨⟨u₁, v₁⟩, M₁⟩ h1 ⟨⟨u₂, v₂⟩, M₂⟩ h2 heq
    have ht_eq : tOf ((u₁, v₁), M₁) = tOf ((u₂, v₂), M₂) := congrArg Prod.fst heq
    have hg_eq : gOf ((u₁, v₁), M₁) = gOf ((u₂, v₂), M₂) := congrArg (fun p => p.2.1) heq
    have hl_eq : locOf ((u₁, v₁), M₁) = locOf ((u₂, v₂), M₂) := congrArg (fun p => p.2.2) heq
    have hu1d := Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).1).1
    have hv1d := Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).1).2
    have hu2d := Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).1).1
    have hv2d := Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).1).2
    have hM1 := Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
    have hM2 := Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
    have hloc_iff_u : ∀ x ∈ Good, ∀ (p : qall.primeFactors), (p : ℕ) ∣ x.1.1 (iOf p) ↔ (locOf x p).1 = 0 ∨ (locOf x p).1 = 2 := by
      intro x _ p; dsimp [locOf]; by_cases hu : (p : ℕ) ∣ x.1.1 (iOf p) <;> by_cases hv : (p : ℕ) ∣ x.1.2 (iOf p) <;> simp [hu, hv]
    have hloc_iff_v : ∀ x ∈ Good, ∀ (p : qall.primeFactors), (p : ℕ) ∣ x.1.2 (iOf p) ↔ (locOf x p).1 = 1 ∨ (locOf x p).1 = 2 := by
      rintro ⟨⟨u, v⟩, M⟩ hx p
      have hpp := Nat.prime_of_mem_primeFactors p.2
      have huv := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1).2 (iOf p)
      have hpip : (p : ℕ) ∣ u (iOf p) ∨ (p : ℕ) ∣ v (iOf p) := hpp.dvd_mul.mp ((huv.symm ▸ hiOf_dvd p).trans (Nat.lcm_dvd_mul _ _))
      dsimp [locOf]
      by_cases hu : (p : ℕ) ∣ u (iOf p) <;> by_cases hv : (p : ℕ) ∣ v (iOf p) <;> simp [hu, hv] at hpip ⊢
    have hloc_iff_M : ∀ x ∈ Good, ∀ (p : qall.primeFactors) (rc : Fin K × Fin K),
        (p : ℕ) ∣ x.2 rc ↔ (locOf x p).2 = some rc := by
      intro x hx p rc
      have hpp := Nat.prime_of_mem_primeFactors p.2
      dsimp [locOf]
      by_cases hex : ∃ rc', (p : ℕ) ∣ x.2 rc'
      · rw [dif_pos hex, Option.some.injEq]
        exact ⟨fun h => huniq_M x hx p _ rc hpp (Classical.choose_spec hex) h, fun h => h ▸ Classical.choose_spec hex⟩
      · rw [dif_neg hex]; simp [show ¬ (p : ℕ) ∣ x.2 rc from fun h => hex ⟨rc, h⟩]
    have hu_eq : u₁ = u₂ := funext fun i => by
      have s1 := (hqt' i).2.2.1.squarefree_of_dvd (Nat.mem_divisors.mp (hu1d i)).1
      have s2 := (hqt' i).2.2.1.squarefree_of_dvd (Nat.mem_divisors.mp (hu2d i)).1
      dsimp only at s1 s2
      rw [squarefree_eq_prod_primeFactors s1, squarefree_eq_prod_primeFactors s2]; congr 1; ext p
      simp only [Nat.mem_primeFactors, ne_eq, s1.ne_zero, s2.ne_zero, not_false_eq_true, and_true]
      constructor
      · rintro ⟨hp, hp1⟩
        have hpq : p ∈ qall.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, (hp1.trans (Nat.mem_divisors.mp (hu1d i)).1).trans (Finset.dvd_prod_of_mem qt (Finset.mem_univ i)), hqall_sq.ne_zero⟩
        have hi := hiOf_uniq ⟨p, hpq⟩ i (hp1.trans (Nat.mem_divisors.mp (hu1d i)).1)
        refine ⟨hp, hi ▸ (hloc_iff_u _ h2 ⟨p, hpq⟩).mpr ?_⟩
        rw [← congrFun hl_eq ⟨p, hpq⟩]; exact (hloc_iff_u _ h1 ⟨p, hpq⟩).mp (hi ▸ hp1)
      · rintro ⟨hp, hp2⟩
        have hpq : p ∈ qall.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, (hp2.trans (Nat.mem_divisors.mp (hu2d i)).1).trans (Finset.dvd_prod_of_mem qt (Finset.mem_univ i)), hqall_sq.ne_zero⟩
        have hi := hiOf_uniq ⟨p, hpq⟩ i (hp2.trans (Nat.mem_divisors.mp (hu2d i)).1)
        refine ⟨hp, hi ▸ (hloc_iff_u _ h1 ⟨p, hpq⟩).mpr ?_⟩
        rw [congrFun hl_eq ⟨p, hpq⟩]; exact (hloc_iff_u _ h2 ⟨p, hpq⟩).mp (hi ▸ hp2)
    have hv_eq : v₁ = v₂ := funext fun i => by
      have s1 := (hqt' i).2.2.1.squarefree_of_dvd (Nat.mem_divisors.mp (hv1d i)).1
      have s2 := (hqt' i).2.2.1.squarefree_of_dvd (Nat.mem_divisors.mp (hv2d i)).1
      dsimp only at s1 s2
      rw [squarefree_eq_prod_primeFactors s1, squarefree_eq_prod_primeFactors s2]; congr 1; ext p
      simp only [Nat.mem_primeFactors, ne_eq, s1.ne_zero, s2.ne_zero, not_false_eq_true, and_true]
      constructor
      · rintro ⟨hp, hp1⟩
        have hpq : p ∈ qall.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, (hp1.trans (Nat.mem_divisors.mp (hv1d i)).1).trans (Finset.dvd_prod_of_mem qt (Finset.mem_univ i)), hqall_sq.ne_zero⟩
        have hi := hiOf_uniq ⟨p, hpq⟩ i (hp1.trans (Nat.mem_divisors.mp (hv1d i)).1)
        refine ⟨hp, hi ▸ (hloc_iff_v _ h2 ⟨p, hpq⟩).mpr ?_⟩
        rw [← congrFun hl_eq ⟨p, hpq⟩]; exact (hloc_iff_v _ h1 ⟨p, hpq⟩).mp (hi ▸ hp1)
      · rintro ⟨hp, hp2⟩
        have hpq : p ∈ qall.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, (hp2.trans (Nat.mem_divisors.mp (hv2d i)).1).trans (Finset.dvd_prod_of_mem qt (Finset.mem_univ i)), hqall_sq.ne_zero⟩
        have hi := hiOf_uniq ⟨p, hpq⟩ i (hp2.trans (Nat.mem_divisors.mp (hv2d i)).1)
        refine ⟨hp, hi ▸ (hloc_iff_v _ h1 ⟨p, hpq⟩).mpr ?_⟩
        rw [congrFun hl_eq ⟨p, hpq⟩]; exact (hloc_iff_v _ h2 ⟨p, hpq⟩).mp (hi ▸ hp2)
    have hM_eq : M₁ = M₂ := funext fun ⟨r, c⟩ => by
      have s1 := (mem_CoordSqf_iff.mp (hM1 (r, c))).2.2.1
      have s2 := (mem_CoordSqf_iff.mp (hM2 (r, c))).2.2.1
      have hdiv_iff : ∀ (n : ℕ) (p : ℕ), p.Prime → ¬ p ∣ qall → (p ∣ n ↔ p ∣ n / Nat.gcd n qall) := fun n p hp hnd => by
        constructor
        · intro hpn
          have hcop : Nat.Coprime p (Nat.gcd n qall) := hp.coprime_iff_not_dvd.mpr fun h => hnd (h.trans (Nat.gcd_dvd_right _ _))
          exact hcop.dvd_of_dvd_mul_right (by rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left n qall)])
        · intro h; exact h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
      dsimp only at s1 s2
      rw [squarefree_eq_prod_primeFactors s1, squarefree_eq_prod_primeFactors s2]; congr 1; ext p
      simp only [Nat.mem_primeFactors, ne_eq, s1.ne_zero, s2.ne_zero, not_false_eq_true, and_true]
      by_cases hpq : p ∣ qall
      · constructor
        · rintro ⟨hp, hp1⟩
          let p' : qall.primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpq, hqall_sq.ne_zero⟩⟩
          exact ⟨hp, (hloc_iff_M _ h2 p' (r, c)).mpr ((congrFun hl_eq p') ▸ (hloc_iff_M _ h1 p' (r, c)).mp hp1)⟩
        · rintro ⟨hp, hp2⟩
          let p' : qall.primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpq, hqall_sq.ne_zero⟩⟩
          exact ⟨hp, (hloc_iff_M _ h1 p' (r, c)).mpr ((congrFun hl_eq p').symm ▸ (hloc_iff_M _ h2 p' (r, c)).mp hp2)⟩
      · by_cases hrc : r = c
        · subst hrc
          have htr := congrFun ht_eq r; dsimp [tOf] at htr
          exact ⟨fun ⟨hp, h⟩ => ⟨hp, (hdiv_iff _ p hp hpq).mpr (htr ▸ (hdiv_iff _ p hp hpq).mp h)⟩,
            fun ⟨hp, h⟩ => ⟨hp, (hdiv_iff _ p hp hpq).mpr (htr.symm ▸ (hdiv_iff _ p hp hpq).mp h)⟩⟩
        · have hgr := congrFun hg_eq (r, c); simp only [gOf, hrc, ne_eq, not_false_eq_true, ↓reduceIte] at hgr
          exact ⟨fun ⟨hp, h⟩ => ⟨hp, (hdiv_iff _ p hp hpq).mpr (hgr ▸ (hdiv_iff _ p hp hpq).mp h)⟩,
            fun ⟨hp, h⟩ => ⟨hp, (hdiv_iff _ p hp hpq).mpr (hgr.symm ▸ (hdiv_iff _ p hp hpq).mp h)⟩⟩
    rw [hu_eq, hv_eq, hM_eq]
  -- Pointwise prime-by-prime weight factorization for each x ∈ Good
  have hwt_eq : ∀ x ∈ Good,
      |wMat x.2| / ((∏ i : Fin K, κ (sdOf x.1.1 x.2 i)) * (∏ c : Fin K, κ (seOf x.1.2 x.2 c))) =
      (1 / ∏ i : Fin K, κ (tOf x i)) * (∏ rc : Fin K × Fin K, 1 / (κ (gOf x rc)) ^ 2) *
        ∏ p : qall.primeFactors, locWt p (locOf x p) := by
    rintro ⟨⟨u, v⟩, M⟩ hx
    have hxf := Finset.mem_filter.mp hx
    have hsd_f := Finset.mem_filter.mp (Finset.mem_filter.mp hxf.2.1).1
    have hse_f := Finset.mem_filter.mp (Finset.mem_filter.mp hxf.2.2).1
    have hsd' := mem_SqfTupleBox_iff.mp hsd_f.1
    have hse' := mem_SqfTupleBox_iff.mp hse_f.1
    have hM := Fintype.mem_piFinset.mp (Finset.mem_product.mp hxf.1).2
    have huv := (Finset.mem_filter.mp (Finset.mem_product.mp hxf.1).1).2
    have hmem := henc_mem _ hx
    have ht_f := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).1
    have hg_f := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
    set mD := ∏ i : Fin K, M (i, i)
    set sD := ∏ i : Fin K, sdOf u M i
    set sE := ∏ c : Fin K, seOf v M c
    set tA := ∏ i : Fin K, tOf ((u, v), M) i
    set gA := ∏ rc : Fin K × Fin K, gOf ((u, v), M) rc
    have hmD_dvd : mD ∣ sD := Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
      (Finset.dvd_lcm (Finset.mem_univ i)).trans (Nat.dvd_lcm_right _ _)
    have hmD_sq : Squarefree mD := hsd_f.2.1.squarefree_of_dvd hmD_dvd
    have hsD_cop : Nat.Coprime sD W := Nat.Coprime.prod_left fun i _ => (hsd' i).2.2.2
    have hsE_cop : Nat.Coprime sE W := Nat.Coprime.prod_left fun c _ => (hse' c).2.2.2
    have hmD_cop : Nat.Coprime mD W := hsD_cop.coprime_dvd_left hmD_dvd
    have htA_cop : Nat.Coprime tA W := Nat.Coprime.prod_left fun i _ => (mem_SqfTupleBox_iff.mp ht_f.1 i).2.2.2
    have hgA_cop : Nat.Coprime gA W := Nat.Coprime.prod_left fun rc _ => (mem_CoordSqf_iff.mp (Fintype.mem_piFinset.mp hg_f.1 rc)).2.2.2
    have hprod_κ : ∀ {ι : Type} [Fintype ι] (f : ι → ℕ),
        Squarefree (∏ i, f i) → (∀ i, Nat.Coprime (f i) W) → (∏ i, κ (f i)) = ∏ p ∈ (∏ i, f i).primeFactors, κ p := by
      intro ι _ f hsq hcop
      have hgen : ∀ s : Finset ι, Squarefree (∏ i ∈ s, f i) → (∏ i ∈ s, κ (f i)) = κ (∏ i ∈ s, f i) := fun s => by
        induction s using Finset.induction_on with
        | empty => intro _; exact hκ1.symm
        | @insert a s has ih =>
          intro hsqs
          rw [Finset.prod_insert has] at hsqs
          rw [Finset.prod_insert has, Finset.prod_insert has]
          have hc : Nat.Coprime (f a) (∏ i ∈ s, f i) := Nat.coprime_of_dvd fun p hp h1 h2 =>
            hp.not_isUnit (hsqs p (mul_dvd_mul h1 h2))
          exact (congrArg (κ (f a) * ·) (ih (hsqs.squarefree_of_dvd (dvd_mul_left _ _)))).trans
            (hκ_mul _ _ (hsqs.squarefree_of_dvd (dvd_mul_right _ _)) (hsqs.squarefree_of_dvd (dvd_mul_left _ _))
              (hcop a) (Nat.Coprime.prod_left fun i _ => hcop i) hc).symm
      rw [hgen Finset.univ hsq, mul_eq_prod_primeFactors hκ1 hκ_mul hsq (Nat.Coprime.prod_left fun i _ => hcop i)]
    have hwMat_abs : |wMat M| = ∏ p ∈ mD.primeFactors, κ p := by
      dsimp [wMat]; rw [Finset.abs_prod,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun rc : Fin K × Fin K => rc.1 = rc.2)]
      have h1 : ∏ rc ∈ Finset.univ.filter (fun rc : Fin K × Fin K => rc.1 = rc.2),
            |if rc.1 = rc.2 then κ (M rc) else (ArithmeticFunction.moebius (M rc) : ℝ)| = ∏ i : Fin K, κ (M (i, i)) :=
        Finset.prod_bij (fun rc _ => rc.1) (fun _ _ => Finset.mem_univ _)
          (fun ⟨r₁, c₁⟩ ha ⟨r₂, c₂⟩ hb h => Prod.ext h (by
            have e1 := (Finset.mem_filter.mp ha).2; have e2 := (Finset.mem_filter.mp hb).2; dsimp at h e1 e2; rw [← e1, ← e2, h]))
          (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun ⟨r, c⟩ ha => by
            have he : r = c := (Finset.mem_filter.mp ha).2
            subst he
            have hm := mem_CoordSqf_iff.mp (hM (r, r))
            simp [abs_of_pos (hκ_pos _ hm.1 hm.2.2.1 hm.2.2.2)])
      have h2 : ∏ rc ∈ Finset.univ.filter (fun rc : Fin K × Fin K => ¬ rc.1 = rc.2),
            |if rc.1 = rc.2 then κ (M rc) else (ArithmeticFunction.moebius (M rc) : ℝ)| = 1 :=
        Finset.prod_eq_one fun rc ha => by
          have hne : rc.1 ≠ rc.2 := (Finset.mem_filter.mp ha).2
          have hsq := moebius_sq_of_squarefree (mem_CoordSqf_iff.mp (hM rc)).2.2.1
          simp only [hne, ↓reduceIte]
          nlinarith only [sq_abs (ArithmeticFunction.moebius (M rc) : ℝ), hsq, abs_nonneg (ArithmeticFunction.moebius (M rc) : ℝ)]
      rw [h1, h2, mul_one]
      exact hprod_κ (ι := Fin K) (fun i => M (i, i)) hmD_sq fun i => (mem_CoordSqf_iff.mp (hM (i, i))).2.2.2
    have hκg : (∏ rc : Fin K × Fin K, (1 : ℝ) / (κ (gOf ((u, v), M) rc)) ^ 2) =
        ∏ p ∈ gA.primeFactors, (1 / (κ p) ^ 2) := by
      have hL : (∏ rc : Fin K × Fin K, (1 : ℝ) / (κ (gOf ((u, v), M) rc)) ^ 2) =
          1 / (∏ rc : Fin K × Fin K, κ (gOf ((u, v), M) rc)) ^ 2 := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
      have hR' : (∏ p ∈ gA.primeFactors, (1 : ℝ) / (κ p) ^ 2) = 1 / (∏ p ∈ gA.primeFactors, κ p) ^ 2 := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
      rw [hL, hR', hprod_κ (ι := Fin K × Fin K) (fun rc => gOf ((u, v), M) rc) hg_f.2.2.1
        fun rc => (mem_CoordSqf_iff.mp (Fintype.mem_piFinset.mp hg_f.1 rc)).2.2.2]
    have hhsd : (∏ i : Fin K, κ (sdOf u M i)) = ∏ p ∈ sD.primeFactors, κ p :=
      hprod_κ (ι := Fin K) (fun i => sdOf u M i) hsd_f.2.1 fun i => (hsd' i).2.2.2
    have hhse : (∏ c : Fin K, κ (seOf v M c)) = ∏ p ∈ sE.primeFactors, κ p :=
      hprod_κ (ι := Fin K) (fun c => seOf v M c) hse_f.2.1 fun c => (hse' c).2.2.2
    have hht : (∏ i : Fin K, κ (tOf ((u, v), M) i)) = ∏ p ∈ tA.primeFactors, κ p :=
      hprod_κ (ι := Fin K) (fun i => tOf ((u, v), M) i) ht_f.2.1 fun i => (mem_SqfTupleBox_iff.mp ht_f.1 i).2.2.2
    rw [hwMat_abs, hκg, hhsd, hhse, hht, Finset.prod_div_distrib, Finset.prod_const_one]
    set P := qall.primeFactors ∪ tA.primeFactors ∪ gA.primeFactors
    have hdisj_qt : Disjoint qall.primeFactors tA.primeFactors := Finset.disjoint_left.mpr fun p hpq hpt => by
      have hpp := Nat.prime_of_mem_primeFactors hpq
      obtain ⟨i, _, hi⟩ := hpp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hpt)
      have hmi := (mem_CoordSqf_iff.mp (hM (i, i))).2.2.1
      exact hpp.not_dvd_one ((coprime_div_of_squarefree hmi (Nat.gcd_dvd_left _ qall)).gcd_eq_one ▸
        Nat.dvd_gcd (Nat.dvd_gcd (hi.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))) (Nat.dvd_of_mem_primeFactors hpq)) hi)
    have hdisj_qg : Disjoint qall.primeFactors gA.primeFactors := Finset.disjoint_left.mpr fun p hpq hpg => by
      have hpp := Nat.prime_of_mem_primeFactors hpq
      obtain ⟨rc, _, hrc⟩ := hpp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hpg)
      dsimp only [gOf] at hrc; by_cases hne : rc.1 ≠ rc.2
      · rw [ite_eq_left hne] at hrc
        have hmi := (mem_CoordSqf_iff.mp (hM rc)).2.2.1
        exact hpp.not_dvd_one ((coprime_div_of_squarefree hmi (Nat.gcd_dvd_left _ qall)).gcd_eq_one ▸
          Nat.dvd_gcd (Nat.dvd_gcd (hrc.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))) (Nat.dvd_of_mem_primeFactors hpq)) hrc)
      · rw [ite_eq_right hne] at hrc; exact hpp.not_dvd_one hrc
    have hdisj_tg : Disjoint tA.primeFactors gA.primeFactors := Finset.disjoint_left.mpr fun p hpt hpg => by
      have hpp := Nat.prime_of_mem_primeFactors hpt
      obtain ⟨i, _, hi⟩ := hpp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hpt)
      obtain ⟨rc, _, hrc⟩ := hpp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hpg)
      dsimp only [gOf] at hrc; by_cases hne : rc.1 ≠ rc.2
      · rw [ite_eq_left hne] at hrc
        have heq := huniq_M _ hx p (i, i) rc hpp (hi.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
          (hrc.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
        exact hne (by rw [← heq])
      · rw [ite_eq_right hne] at hrc; exact hpp.not_dvd_one hrc
    have hsub_all : ∀ s ∈ ({mD.primeFactors, sD.primeFactors, sE.primeFactors} : Finset (Finset ℕ)), s ⊆ P := by
      have hu1d := Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp hxf.1).1).1).1
      have hv1d := Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp hxf.1).1).1).2
      have hsubM : ∀ (p : ℕ) (rc : Fin K × Fin K), p.Prime → p ∣ M rc → p ∈ P := fun p ⟨r, c⟩ hp hpm => by
        by_cases hpq : p ∣ qall
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, hpq, hqall_sq.ne_zero⟩))
        · have hcop : Nat.Coprime p (Nat.gcd (M (r, c)) qall) := hp.coprime_iff_not_dvd.mpr fun h => hpq (h.trans (Nat.gcd_dvd_right _ _))
          have hpd : p ∣ M (r, c) / Nat.gcd (M (r, c)) qall := hcop.dvd_of_dvd_mul_right (by rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)])
          by_cases hrc : r = c
          · subst hrc; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ r)), ht_f.2.1.ne_zero⟩))
          · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, (show p ∣ gOf ((u, v), M) (r, c) by simp [gOf, hrc, hpd]).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ (r, c))), hg_f.2.2.1.ne_zero⟩)
      have hsD_sub : sD.primeFactors ⊆ P := fun p hp => by
        have hpp := Nat.prime_of_mem_primeFactors hp
        obtain ⟨i, _, hi⟩ := hpp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hp)
        rcases hpp.dvd_mul.mp (hi.trans (Nat.lcm_dvd_mul _ _)) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
            ⟨hpp, (h1.trans (Nat.mem_divisors.mp (hu1d i)).1).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)), hqall_sq.ne_zero⟩))
        · obtain ⟨c, _, hc⟩ := hpp.prime.exists_mem_finset_dvd (h2.trans (Finset.lcm_dvd_prod _ _))
          exact hsubM p (i, c) hpp hc
      have hsE_sub : sE.primeFactors ⊆ P := fun p hp => by
        have hpp := Nat.prime_of_mem_primeFactors hp
        obtain ⟨c, _, hc⟩ := hpp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hp)
        rcases hpp.dvd_mul.mp (hc.trans (Nat.lcm_dvd_mul _ _)) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
            ⟨hpp, (h1.trans (Nat.mem_divisors.mp (hv1d c)).1).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ c)), hqall_sq.ne_zero⟩))
        · obtain ⟨r, _, hr⟩ := hpp.prime.exists_mem_finset_dvd (h2.trans (Finset.lcm_dvd_prod _ _))
          exact hsubM p (r, c) hpp hr
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact (Nat.primeFactors_mono hmD_dvd hsd_f.2.1.ne_zero).trans hsD_sub
      · exact hsD_sub
      · exact hsE_sub
    have hext : ∀ s : Finset ℕ, s ⊆ P → (∏ p ∈ s, κ p) = ∏ p ∈ P, if p ∈ s then κ p else 1 := fun s hs =>
      (Finset.prod_congr rfl fun p hp => (ite_eq_left hp).symm).trans (Finset.prod_subset hs fun p _ hp => ite_eq_right hp)
    rw [hext mD.primeFactors (hsub_all _ (by simp)), hext sD.primeFactors (hsub_all _ (by simp)),
      hext sE.primeFactors (hsub_all _ (by simp)), ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib,
      Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_qg, hdisj_tg⟩), Finset.prod_union hdisj_qt]
    have hq_part : (∏ p ∈ qall.primeFactors,
          (if p ∈ mD.primeFactors then κ p else 1) / ((if p ∈ sD.primeFactors then κ p else 1) * (if p ∈ sE.primeFactors then κ p else 1))) =
        ∏ p : qall.primeFactors, locWt p (locOf ((u, v), M) p) := by
      rw [← Finset.prod_coe_sort qall.primeFactors]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hpp := Nat.prime_of_mem_primeFactors p.2
      have hpW := hqall_cop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors p.2)
      have hκp : κ p ≠ 0 := (hκ_pos p hpp.one_le hpp.squarefree hpW).ne'
      set ip := iOf p
      have hu1d := Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp hxf.1).1).1).1
      have hv1d := Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp hxf.1).1).1).2
      have hpdvd : ∀ {ι : Type} (s : Finset ι) (f : ι → ℕ), (p : ℕ) ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, (p : ℕ) ∣ f i :=
        fun s f => ⟨fun h => hpp.prime.exists_mem_finset_dvd h, fun ⟨i, hi, hd⟩ => hd.trans (Finset.dvd_prod_of_mem f hi)⟩
      have hm_iff : (p : ℕ) ∈ mD.primeFactors ↔ ∃ i : Fin K, (p : ℕ) ∣ M (i, i) := by
        simp [mD, Nat.mem_primeFactors, hpp, hmD_sq.ne_zero, hpdvd]
      have hd_iff : (p : ℕ) ∈ sD.primeFactors ↔ (p : ℕ) ∣ u ip ∨ ∃ rc : Fin K × Fin K, (p : ℕ) ∣ M rc := by
        simp only [sD, sdOf, Nat.mem_primeFactors, hpp, hsd_f.2.1.ne_zero, ne_eq, not_false_eq_true, true_and, and_true, hpdvd, Finset.mem_univ]
        constructor
        · rintro ⟨i, hi⟩
          rcases hpp.dvd_mul.mp (hi.trans (Nat.lcm_dvd_mul _ _)) with h1 | h2
          · left; dsimp only [ip]; rwa [← hiOf_uniq p i (h1.trans (Nat.mem_divisors.mp (hu1d i)).1)]
          · right; obtain ⟨c, _, hc⟩ := hpp.prime.exists_mem_finset_dvd (h2.trans (Finset.lcm_dvd_prod _ _)); exact ⟨(i, c), hc⟩
        · rintro (h1 | ⟨⟨r, c⟩, h2⟩)
          · exact ⟨ip, h1.trans (Nat.dvd_lcm_left _ _)⟩
          · exact ⟨r, h2.trans ((Finset.dvd_lcm (Finset.mem_univ c)).trans (Nat.dvd_lcm_right _ _))⟩
      have he_iff : (p : ℕ) ∈ sE.primeFactors ↔ (p : ℕ) ∣ v ip ∨ ∃ rc : Fin K × Fin K, (p : ℕ) ∣ M rc := by
        simp only [sE, seOf, Nat.mem_primeFactors, hpp, hse_f.2.1.ne_zero, ne_eq, not_false_eq_true, true_and, and_true, hpdvd, Finset.mem_univ]
        constructor
        · rintro ⟨c, hc⟩
          rcases hpp.dvd_mul.mp (hc.trans (Nat.lcm_dvd_mul _ _)) with h1 | h2
          · left; dsimp only [ip]; rwa [← hiOf_uniq p c (h1.trans (Nat.mem_divisors.mp (hv1d c)).1)]
          · right; obtain ⟨r, _, hr⟩ := hpp.prime.exists_mem_finset_dvd (h2.trans (Finset.lcm_dvd_prod _ _)); exact ⟨(r, c), hr⟩
        · rintro (h1 | ⟨⟨r, c⟩, h2⟩)
          · exact ⟨ip, h1.trans (Nat.dvd_lcm_left _ _)⟩
          · exact ⟨c, h2.trans ((Finset.dvd_lcm (Finset.mem_univ r)).trans (Nat.dvd_lcm_right _ _))⟩
      have hpip : (p : ℕ) ∣ u ip ∨ (p : ℕ) ∣ v ip := hpp.dvd_mul.mp (((huv ip).symm ▸ hiOf_dvd p).trans (Nat.lcm_dvd_mul _ _))
      dsimp only [locWt, locOf]
      by_cases hex : ∃ rc : Fin K × Fin K, (p : ℕ) ∣ M rc
      · rw [dif_pos hex]
        set rc := Classical.choose hex
        have hrc : (p : ℕ) ∣ M rc := Classical.choose_spec hex
        have hmemD : (p : ℕ) ∈ sD.primeFactors := hd_iff.mpr (Or.inr hex)
        have hmemE : (p : ℕ) ∈ sE.primeFactors := he_iff.mpr (Or.inr hex)
        have hmem_loc := Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2 p
        dsimp only [locOf, ValidLoc] at hmem_loc; rw [dif_pos hex] at hmem_loc
        by_cases hdiag_rc : rc = (ip, ip)
        · have hmemM : (p : ℕ) ∈ mD.primeFactors := hm_iff.mpr ⟨ip, hdiag_rc ▸ hrc⟩
          rw [if_pos hmemM, if_pos hmemD, if_pos hmemE, hdiag_rc]
          by_cases hu : (p : ℕ) ∣ u ip <;> by_cases hv : (p : ℕ) ∣ v ip <;> simp [ip, hu, hv, hκp]
        · have hnotM : (p : ℕ) ∉ mD.primeFactors := fun hm => by
            obtain ⟨i, hi⟩ := hm_iff.mp hm
            have h1 : rc = (i, i) := huniq_M _ hx p rc (i, i) hpp hrc hi
            have hi_eq : i = ip := by
              by_contra hne
              rcases hpip with hu | hv
              · have hp2 := Finset.prod_dvd_prod_of_subset {i, ip} Finset.univ (sdOf u M) (Finset.subset_univ _)
                rw [Finset.prod_pair hne] at hp2
                exact hpp.not_isUnit (hsd_f.2.1 p ((mul_dvd_mul
                  (hi.trans ((Finset.dvd_lcm (Finset.mem_univ i)).trans (Nat.dvd_lcm_right _ _)))
                  (hu.trans (Nat.dvd_lcm_left _ _))).trans hp2))
              · have hp2 := Finset.prod_dvd_prod_of_subset {i, ip} Finset.univ (seOf v M) (Finset.subset_univ _)
                rw [Finset.prod_pair hne] at hp2
                exact hpp.not_isUnit (hse_f.2.1 p ((mul_dvd_mul
                  (hi.trans ((Finset.dvd_lcm (Finset.mem_univ i)).trans (Nat.dvd_lcm_right _ _)))
                  (hv.trans (Nat.dvd_lcm_left _ _))).trans hp2))
            exact hdiag_rc (h1.trans (hi_eq ▸ rfl))
          rw [if_neg hnotM, if_pos hmemD, if_pos hmemE]
          by_cases hu : (p : ℕ) ∣ u ip <;> by_cases hv : (p : ℕ) ∣ v ip <;> simp [ip, hu, hv, hdiag_rc, sq]
      · rw [dif_neg hex]
        have hnotM : (p : ℕ) ∉ mD.primeFactors := fun hm => by obtain ⟨i, hi⟩ := hm_iff.mp hm; exact hex ⟨(i, i), hi⟩
        rw [if_neg hnotM]
        by_cases hu : (p : ℕ) ∣ u ip <;> by_cases hv : (p : ℕ) ∣ v ip
        · rw [if_pos (hd_iff.mpr (Or.inl hu)), if_pos (he_iff.mpr (Or.inl hv))]; dsimp only [ip] at *; simp [hu, hv, sq]
        · rw [if_pos (hd_iff.mpr (Or.inl hu)), if_neg (by simp [he_iff, hv, hex])]; dsimp only [ip] at *; simp [hu, hv]
        · rw [if_neg (by simp [hd_iff, hu, hex]), if_pos (he_iff.mpr (Or.inl hv))]; dsimp only [ip] at *; simp [hu, hv]
        · rcases hpip with h | h <;> contradiction
    have ht_part : (∏ p ∈ tA.primeFactors,
          (if p ∈ mD.primeFactors then κ p else 1) / ((if p ∈ sD.primeFactors then κ p else 1) * (if p ∈ sE.primeFactors then κ p else 1))) =
        (∏ p ∈ tA.primeFactors, κ p)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpW := htA_cop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
      have hκp : κ p ≠ 0 := (hκ_pos p hpp.one_le hpp.squarefree hpW).ne'
      obtain ⟨i, _, hi⟩ := hpp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hp)
      have hmi : p ∣ M (i, i) := hi.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
      have h1 : p ∈ mD.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hmi.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)), hmD_sq.ne_zero⟩
      have h2 : p ∈ sD.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, (hmi.trans ((Finset.dvd_lcm (Finset.mem_univ i)).trans (Nat.dvd_lcm_right _ _))).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)), hsd_f.2.1.ne_zero⟩
      have h3 : p ∈ sE.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, (hmi.trans ((Finset.dvd_lcm (Finset.mem_univ i)).trans (Nat.dvd_lcm_right _ _))).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)), hse_f.2.1.ne_zero⟩
      rw [if_pos h1, if_pos h2, if_pos h3]; field_simp [hκp]
    have hg_part : (∏ p ∈ gA.primeFactors,
          (if p ∈ mD.primeFactors then κ p else 1) / ((if p ∈ sD.primeFactors then κ p else 1) * (if p ∈ sE.primeFactors then κ p else 1))) =
        ∏ p ∈ gA.primeFactors, 1 / (κ p) ^ 2 := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨⟨r, c⟩, _, hrc⟩ := hpp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hp)
      dsimp only [gOf] at hrc; by_cases hne : r ≠ c
      · rw [ite_eq_left hne] at hrc
        have hmrc : p ∣ M (r, c) := hrc.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
        have h1 : p ∉ mD.primeFactors := fun hm => by
          obtain ⟨i, _, hi⟩ := hpp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hm)
          exact hne (by have h := huniq_M _ hx p (r, c) (i, i) hpp hmrc hi; exact (congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
        have h2 : p ∈ sD.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, (hmrc.trans ((Finset.dvd_lcm (Finset.mem_univ c)).trans (Nat.dvd_lcm_right _ _))).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ r)), hsd_f.2.1.ne_zero⟩
        have h3 : p ∈ sE.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, (hmrc.trans ((Finset.dvd_lcm (Finset.mem_univ r)).trans (Nat.dvd_lcm_right _ _))).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ c)), hse_f.2.1.ne_zero⟩
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, sq]
      · rw [ite_eq_right hne] at hrc; exact absurd hrc hpp.not_dvd_one
    rw [hq_part, ht_part, hg_part]; simp only [one_div, Finset.prod_inv_distrib]; ring
  have hmain_tri : |∑ x ∈ Good, sgnUV x.1.1 x.1.2 * wMat x.2 * Tsum (sdOf x.1.1 x.2) * Tsum (seOf x.1.2 x.2)| ≤
      C_z ^ 2 * (∑ t ∈ Tj, (Ymarg R W j y t) ^ 2 / (∏ i : Fin K, κ (t i))) *
        (∑ g ∈ GBox, ∏ rc : Fin K × Fin K, 1 / (κ (g rc)) ^ 2) *
        (∑ l ∈ LBox, ∏ p : qall.primeFactors, locWt p (l p)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ x ∈ Good,
        |sgnUV x.1.1 x.1.2 * wMat x.2 * Tsum (sdOf x.1.1 x.2) * Tsum (seOf x.1.2 x.2)| ≤
        C_z ^ 2 * ((Ymarg R W j y (tOf x)) ^ 2 / (∏ i : Fin K, κ (tOf x i))) *
          (∏ rc : Fin K × Fin K, 1 / (κ (gOf x rc)) ^ 2) *
          (∏ p : qall.primeFactors, locWt p (locOf x p)) := by
      intro x hx
      have hxf := Finset.mem_filter.mp hx
      have hsd' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxf.2.1).1).1
      have hse' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxf.2.2).1).1
      have hsgn : |sgnUV x.1.1 x.1.2| = 1 := by
        dsimp [sgnUV]; rw [Finset.abs_prod]; exact Finset.prod_eq_one fun _ _ => by simp
      rw [abs_mul, abs_mul, abs_mul, hsgn, one_mul]
      have hd_b := hT_bd _ hxf.2.1
      have he_b := hT_bd _ hxf.2.2
      have ht_dvd_d : ∀ i, tOf x i ∣ sdOf x.1.1 x.2 i := fun i =>
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans ((Finset.dvd_lcm (Finset.mem_univ i)).trans (Nat.dvd_lcm_right _ _))
      have ht_dvd_e : ∀ i, tOf x i ∣ seOf x.1.2 x.2 i := fun i =>
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans ((Finset.dvd_lcm (Finset.mem_univ i)).trans (Nat.dvd_lcm_right _ _))
      have hYd : Ymarg R W j y (sdOf x.1.1 x.2) ≤ Ymarg R W j y (tOf x) := by
        conv_lhs => rw [show sdOf x.1.1 x.2 = fun i => tOf x i * (sdOf x.1.1 x.2 i / tOf x i) from funext fun i => (Nat.mul_div_cancel' (ht_dvd_d i)).symm]
        exact Ymarg_mul_le_pub j y hy_dec _ _ (fun i => Nat.div_pos (Nat.le_of_dvd (hsd' i).1 (ht_dvd_d i))
          (Nat.pos_of_dvd_of_pos (ht_dvd_d i) (hsd' i).1)) (by
            have h : sdOf x.1.1 x.2 j = 1 := (Finset.mem_filter.mp hxf.2.1).2
            have htj : tOf x j = 1 := Nat.dvd_one.mp (h ▸ ht_dvd_d j)
            change sdOf x.1.1 x.2 j / tOf x j = 1; rw [h, htj])
      have hYe : Ymarg R W j y (seOf x.1.2 x.2) ≤ Ymarg R W j y (tOf x) := by
        conv_lhs => rw [show seOf x.1.2 x.2 = fun i => tOf x i * (seOf x.1.2 x.2 i / tOf x i) from funext fun i => (Nat.mul_div_cancel' (ht_dvd_e i)).symm]
        exact Ymarg_mul_le_pub j y hy_dec _ _ (fun i => Nat.div_pos (Nat.le_of_dvd (hse' i).1 (ht_dvd_e i))
          (Nat.pos_of_dvd_of_pos (ht_dvd_e i) (hse' i).1)) (by
            have h : seOf x.1.2 x.2 j = 1 := (Finset.mem_filter.mp hxf.2.2).2
            have htj : tOf x j = 1 := Nat.dvd_one.mp (h ▸ ht_dvd_e j)
            change seOf x.1.2 x.2 j / tOf x j = 1; rw [h, htj])
      have hkd_pos : 0 < ∏ i : Fin K, κ (sdOf x.1.1 x.2 i) := Finset.prod_pos fun i _ => hκ_pos _ (hsd' i).1 (hsd' i).2.2.1 (hsd' i).2.2.2
      have hke_pos : 0 < ∏ c : Fin K, κ (seOf x.1.2 x.2 c) := Finset.prod_pos fun c _ => hκ_pos _ (hse' c).1 (hse' c).2.2.1 (hse' c).2.2.2
      have hmul : |wMat x.2| * |Tsum (sdOf x.1.1 x.2)| * |Tsum (seOf x.1.2 x.2)| ≤
          C_z ^ 2 * (Ymarg R W j y (tOf x)) ^ 2 *
            (|wMat x.2| / ((∏ i : Fin K, κ (sdOf x.1.1 x.2 i)) * (∏ c : Fin K, κ (seOf x.1.2 x.2 c)))) := by
        have hb1 := hd_b.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYd hCz) hkd_pos.le)
        have hb2 := he_b.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYe hCz) hke_pos.le)
        have h12 := mul_le_mul hb1 hb2 (abs_nonneg _) (div_nonneg (mul_nonneg hCz (Ymarg_nonneg_pub j y hy_nn _)) hkd_pos.le)
        have h123 := mul_le_mul_of_nonneg_left h12 (abs_nonneg (wMat x.2))
        have hTf : ∀ s : Fin K → ℕ, Tsum s = ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, s i ∣ d i), lam d / (∏ i : Fin K, ψ (d i)) := fun s => by
          dsimp only [Tsum, Tj]; rw [Finset.filter_filter]
        rw [hTf, hTf, mul_assoc]
        exact h123.trans_eq (by ring)
      rw [hwt_eq x hx] at hmul
      linarith [show C_z ^ 2 * (Ymarg R W j y (tOf x)) ^ 2 *
        (1 / (∏ i : Fin K, κ (tOf x i)) * (∏ rc : Fin K × Fin K, 1 / (κ (gOf x rc)) ^ 2) * ∏ p : qall.primeFactors, locWt p (locOf x p)) =
        C_z ^ 2 * ((Ymarg R W j y (tOf x)) ^ 2 / (∏ i : Fin K, κ (tOf x i))) *
          (∏ rc : Fin K × Fin K, 1 / (κ (gOf x rc)) ^ 2) * ∏ p : qall.primeFactors, locWt p (locOf x p) by ring]
    have hprod_sum : C_z ^ 2 * (∑ t ∈ Tj, (Ymarg R W j y t) ^ 2 / (∏ i : Fin K, κ (t i))) *
          (∑ g ∈ GBox, ∏ rc : Fin K × Fin K, 1 / (κ (g rc)) ^ 2) *
          (∑ l ∈ LBox, ∏ p : qall.primeFactors, locWt p (l p)) =
        ∑ y3 ∈ Tj ×ˢ (GBox ×ˢ LBox), C_z ^ 2 * ((Ymarg R W j y y3.1) ^ 2 / (∏ i : Fin K, κ (y3.1 i))) *
          (∏ rc : Fin K × Fin K, 1 / (κ (y3.2.1 rc)) ^ 2) * (∏ p : qall.primeFactors, locWt p (y3.2.2 p)) := by
      have hstep : C_z ^ 2 * (∑ t ∈ Tj, (Ymarg R W j y t) ^ 2 / (∏ i : Fin K, κ (t i))) *
            (∑ g ∈ GBox, ∏ rc : Fin K × Fin K, 1 / (κ (g rc)) ^ 2) *
            (∑ l ∈ LBox, ∏ p : qall.primeFactors, locWt p (l p)) =
          ∑ t ∈ Tj, ∑ g ∈ GBox, ∑ l ∈ LBox,
            C_z ^ 2 * ((Ymarg R W j y t) ^ 2 / (∏ i : Fin K, κ (t i))) *
              (∏ rc : Fin K × Fin K, 1 / (κ (g rc)) ^ 2) * (∏ p : qall.primeFactors, locWt p (l p)) := by
        symm
        exact (Finset.sum_congr rfl fun t _ =>
          (Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm).trans
            ((Finset.sum_mul _ _ _).symm.trans (congrArg (· * _) (Finset.mul_sum _ _ _).symm))).trans
          ((Finset.sum_mul _ _ _).symm.trans (congrArg (· * _) ((Finset.sum_mul _ _ _).symm.trans
            (congrArg (· * _) (Finset.mul_sum _ _ _).symm))))
      exact hstep.trans (by symm; rw [Finset.sum_product]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_product _ _ _)
    have hnn3 : ∀ y3 ∈ Tj ×ˢ (GBox ×ˢ LBox), 0 ≤ C_z ^ 2 * ((Ymarg R W j y y3.1) ^ 2 / (∏ i : Fin K, κ (y3.1 i))) *
        (∏ rc : Fin K × Fin K, 1 / (κ (y3.2.1 rc)) ^ 2) * (∏ p : qall.primeFactors, locWt p (y3.2.2 p)) := fun ⟨t, g, l⟩ hy3 => by
      have ht' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hy3).1).1).1
      refine mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _)
        (Finset.prod_nonneg fun i _ => (hκ_pos _ (ht' i).1 (ht' i).2.2.1 (ht' i).2.2.2).le)))
        (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun p _ => by
          have hpp := Nat.prime_of_mem_primeFactors p.2
          have := (hκ_pos p hpp.one_le hpp.squarefree (hqall_cop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors p.2))).le
          dsimp [locWt]; split_ifs <;> positivity)
    rw [hprod_sum]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_image (f := fun y3 : (Fin K → ℕ) × ((Fin K × Fin K → ℕ) × (qall.primeFactors → Fin 3 × Option (Fin K × Fin K))) =>
      C_z ^ 2 * ((Ymarg R W j y y3.1) ^ 2 / (∏ i : Fin K, κ (y3.1 i))) *
        (∏ rc : Fin K × Fin K, 1 / (κ (y3.2.1 rc)) ^ 2) * (∏ p : qall.primeFactors, locWt p (y3.2.2 p))) henc_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; exact henc_mem x hx) (fun z hz _ => hnn3 z hz)
  have hGBox_le : ∑ g ∈ GBox, ∏ rc : Fin K × Fin K, 1 / (κ (g rc)) ^ 2 ≤ 2 := by
    have hmaps : ∀ g ∈ GBox, ∏ rc : Fin K × Fin K, g rc ∈ SF W R := fun g hg => by
      have hgf := Finset.mem_filter.mp hg
      have hg' := fun rc => mem_CoordSqf_iff.mp (Fintype.mem_piFinset.mp hgf.1 rc)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Finset.prod_pos fun rc _ => (hg' rc).1), hgf.2.2.2⟩,
        hgf.2.2.1, Nat.Coprime.prod_left fun rc _ => (hg' rc).2.2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.sum_le_sum fun n hn => ?_).trans
      (sum_pow_omega_div_totient_sq_le (C := 4 * ((K * K : ℕ) : ℝ)) (by positivity) (by omega)
        (by exact_mod_cast (by omega : 8 * (4 * (K * K)) ≤ D)))
    have hnsq := (Finset.mem_filter.mp hn).2.1
    have hncop := (Finset.mem_filter.mp hn).2.2
    have hterm_le : ∀ g ∈ GBox.filter (fun g => ∏ rc, g rc = n),
        ∏ rc : Fin K × Fin K, 1 / (κ (g rc)) ^ 2 ≤ (4 : ℝ) ^ n.primeFactors.card / (n.totient : ℝ) ^ 2 := fun g hg => by
      have hgf := Finset.mem_filter.mp (Finset.mem_filter.mp hg).1
      have hgn : ∏ rc, g rc = n := (Finset.mem_filter.mp hg).2
      have hpt : ∀ rc : Fin K × Fin K, 1 / (κ (g rc)) ^ 2 ≤ (4 : ℝ) ^ (g rc).primeFactors.card / ((g rc).totient : ℝ) ^ 2 := fun rc => by
        have hrc := mem_CoordSqf_iff.mp (Fintype.mem_piFinset.mp hgf.1 rc)
        have hlow : ((g rc).totient : ℝ) / (2 : ℝ) ^ (g rc).primeFactors.card ≤ κ (g rc) := by
          rw [mul_eq_prod_primeFactors hκ1 hκ_mul hrc.2.2.1 hrc.2.2.2, squarefree_totient_eq_prod hrc.2.2.1,
            Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_div_distrib]
          exact TZPS.prod_le_prod_nonneg (fun _ _ => by positivity) fun p hp => by
            have hpp := Nat.prime_of_mem_primeFactors hp
            simpa [Nat.totient_prime hpp] using hκ_half p hpp (gt_D_of_mem_primeFactors_coprime hrc.2.2.2 hp)
        have hpos1 : 0 < ((g rc).totient : ℝ) / (2 : ℝ) ^ (g rc).primeFactors.card :=
          div_pos (by exact_mod_cast Nat.totient_pos.mpr hrc.1) (by positivity)
        have hsq := pow_le_pow_left₀ hpos1.le hlow 2
        refine (one_div_le_one_div_of_le (sq_pos_of_pos hpos1) hsq).trans_eq ?_
        rw [div_pow, one_div_div, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hprod_tot : ∏ rc : Fin K × Fin K, (g rc).totient = n.totient := by
        rw [← hgn]; have hsq := hgf.2.2.1
        have hgen : ∀ s : Finset (Fin K × Fin K), Squarefree (∏ rc ∈ s, g rc) →
            ∏ rc ∈ s, (g rc).totient = (∏ rc ∈ s, g rc).totient := fun s => by
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert a s has ih =>
            intro hsqs; rw [Finset.prod_insert has] at hsqs; rw [Finset.prod_insert has, Finset.prod_insert has]
            have hc : Nat.Coprime (g a) (∏ rc ∈ s, g rc) := Nat.coprime_of_dvd fun p hp h1 h2 => hp.not_isUnit (hsqs p (mul_dvd_mul h1 h2))
            rw [ih (hsqs.squarefree_of_dvd (dvd_mul_left _ _)), ← Nat.totient_mul hc]
        exact hgen Finset.univ hsq
      have hprod_pf : ∑ rc : Fin K × Fin K, (g rc).primeFactors.card = n.primeFactors.card := by
        rw [← hgn]; have hsq := hgf.2.2.1
        have hgen : ∀ s : Finset (Fin K × Fin K), Squarefree (∏ rc ∈ s, g rc) →
            ∑ rc ∈ s, (g rc).primeFactors.card = (∏ rc ∈ s, g rc).primeFactors.card := fun s => by
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert a s has ih =>
            intro hsqs; rw [Finset.prod_insert has] at hsqs; rw [Finset.prod_insert has, Finset.sum_insert has]
            have hc : Nat.Coprime (g a) (∏ rc ∈ s, g rc) := Nat.coprime_of_dvd fun p hp h1 h2 => hp.not_isUnit (hsqs p (mul_dvd_mul h1 h2))
            rw [hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors, ih (hsqs.squarefree_of_dvd (dvd_mul_left _ _))]
        exact hgen Finset.univ hsq
      refine (TZPS.prod_le_prod_nonneg (fun _ _ => by positivity) fun rc _ => hpt rc).trans_eq ?_
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow, ← Nat.cast_prod, hprod_tot, hprod_pf]
    have hcard : (GBox.filter (fun g => ∏ rc, g rc = n)).card ≤ (K * K) ^ n.primeFactors.card := by
      let eqv := Fintype.equivFinOfCardEq (show Fintype.card (Fin K × Fin K) = K * K by simp)
      let S := (Fintype.piFinset (fun _ : Fin (K * K) => n.divisors)).filter fun r => ∏ i : Fin (K * K), r i = n
      have hinj : ∀ g₁ ∈ GBox.filter (fun g => ∏ rc, g rc = n), ∀ g₂ ∈ GBox.filter (fun g => ∏ rc, g rc = n),
          (fun i => g₁ (eqv.symm i)) = (fun i => g₂ (eqv.symm i)) → g₁ = g₂ := fun g₁ _ g₂ _ h =>
        funext fun rc => by simpa using congrFun h (eqv rc)
      have hsub : (GBox.filter (fun g => ∏ rc, g rc = n)).image (fun g i => g (eqv.symm i)) ⊆ S := by
        intro r hr; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hr
        have hgn : ∏ rc, g rc = n := (Finset.mem_filter.mp hg).2
        have hprod : ∏ i : Fin (K * K), g (eqv.symm i) = n := (Equiv.prod_comp eqv.symm g).trans hgn
        exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
          Nat.mem_divisors.mpr ⟨hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i), hnsq.ne_zero⟩, hprod⟩
      exact (Finset.card_image_of_injOn hinj).symm.trans_le ((Finset.card_le_card hsub).trans (card_factorizations_le hnsq))
    calc
      ∑ g ∈ GBox.filter (fun g => ∏ rc, g rc = n), ∏ rc : Fin K × Fin K, 1 / (κ (g rc)) ^ 2
          ≤ ((GBox.filter (fun g => ∏ rc, g rc = n)).card : ℝ) * ((4 : ℝ) ^ n.primeFactors.card / (n.totient : ℝ) ^ 2) :=
        (Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (((K * K : ℕ) : ℝ) ^ n.primeFactors.card) * ((4 : ℝ) ^ n.primeFactors.card / (n.totient : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (4 * ((K * K : ℕ) : ℝ)) ^ n.primeFactors.card / (n.totient : ℝ) ^ 2 := by rw [mul_pow]; ring
  have hLBox_le : ∑ l ∈ LBox, ∏ p : qall.primeFactors, locWt p (l p) ≤
      (16 : ℝ) ^ qall.primeFactors.card / (qall.totient : ℝ) := by
    rw [← Finset.prod_univ_sum (t := ValidLoc) (f := locWt)]
    have hphi_eq : (16 : ℝ) ^ qall.primeFactors.card / (qall.totient : ℝ) =
        ∏ p : qall.primeFactors, (16 : ℝ) / ((p : ℕ).totient : ℝ) := by
      rw [Finset.prod_coe_sort qall.primeFactors (fun p => (16 : ℝ) / (p.totient : ℝ)), Finset.prod_div_distrib, Finset.prod_const,
        ← Nat.cast_prod, squarefree_totient_eq_prod hqall_sq]
      congr 2; exact Finset.prod_congr rfl fun p hp => (Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)).symm
    rw [hphi_eq]
    refine TZPS.prod_le_prod_nonneg (fun p _ => Finset.sum_nonneg fun α _ => by
      have hpp := Nat.prime_of_mem_primeFactors p.2
      have := (hκ_pos p hpp.one_le hpp.squarefree (hqall_cop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors p.2))).le
      dsimp [locWt]; split_ifs <;> positivity) fun p _ => ?_
    have hpp := Nat.prime_of_mem_primeFactors p.2
    have hpD : D < (p : ℕ) := gt_D_of_mem_primeFactors_coprime hqall_cop p.2
    have hpW := hqall_cop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors p.2)
    have hκh := hκ_half p hpp hpD
    have hphip : (D : ℝ) ≤ ((p : ℕ).totient : ℝ) := by rw [Nat.totient_prime hpp]; exact_mod_cast (show D ≤ (p : ℕ) - 1 by omega)
    have hκp : 0 < κ p := hκ_pos p hpp.one_le hpp.squarefree hpW
    have hK_le_κ : 2 * (K : ℝ) ≤ κ p := by
      have : (4 : ℝ) * (K : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 4 * K ≤ D)
      linarith
    have h1_le_κ : 1 ≤ κ p := by
      have : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
      linarith
    set ip := iOf p
    have hunion : ∀ (s t : Finset (Fin 3 × Option (Fin K × Fin K))),
        ∑ α ∈ s ∪ t, locWt p α ≤ ∑ α ∈ s, locWt p α + ∑ α ∈ t, locWt p α := fun s t => by
      have hui := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := locWt p)
      have hnn : 0 ≤ ∑ α ∈ s ∩ t, locWt p α := Finset.sum_nonneg fun α _ => by dsimp [locWt]; split_ifs <;> positivity
      linarith
    let baseSet : Finset (Fin 3 × Option (Fin K × Fin K)) :=
      {((0 : Fin 3), none), (0, some (ip, ip)), (1, none), (1, some (ip, ip)), (2, none), (2, some (ip, ip))}
    have hbase : ∑ α ∈ baseSet, locWt p α ≤ 6 / κ p := by
      have hcard6 : baseSet.card ≤ 6 := by
        dsimp only [baseSet]
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (by simp)))))))))
      have hle : ∀ α, locWt p α ≤ 1 / κ p := fun α => by
        dsimp [locWt]; split_ifs
        · exact le_rfl
        · exact one_div_le_one_div_of_le hκp (by nlinarith)
      exact (Finset.sum_le_sum fun α _ => hle α).trans (by rw [Finset.sum_const, nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard6 : (baseSet.card : ℝ) ≤ 6) (by positivity)).trans_eq (by ring))
    have hrow : ∑ α ∈ (Finset.univ.erase ip).image (fun c => ((0 : Fin 3), some (ip, c))), locWt p α ≤ (K : ℝ) / (κ p) ^ 2 := by
      have hrw : ∀ c ∈ Finset.univ.erase ip, locWt p ((0 : Fin 3), some (ip, c)) = 1 / (κ p) ^ 2 := by
        intro c hc
        have hne : c ≠ ip := (Finset.mem_erase.mp hc).1
        dsimp only [locWt]
        exact ite_eq_right (by dsimp only [ip] at hne ⊢; simp [hne])
      rw [Finset.sum_image (fun c₁ _ c₂ _ h => by cases h; rfl), Finset.sum_congr rfl hrw, Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin K) : ((Finset.univ.erase ip).card : ℝ) ≤ (K : ℝ)) (by positivity)).trans_eq (by ring)
    have hcol : ∑ α ∈ (Finset.univ.erase ip).image (fun r => ((1 : Fin 3), some (r, ip))), locWt p α ≤ (K : ℝ) / (κ p) ^ 2 := by
      have hrw : ∀ r ∈ Finset.univ.erase ip, locWt p ((1 : Fin 3), some (r, ip)) = 1 / (κ p) ^ 2 := by
        intro r hr
        have hne : r ≠ ip := (Finset.mem_erase.mp hr).1
        dsimp only [locWt]
        exact ite_eq_right (by dsimp only [ip] at hne ⊢; simp [hne])
      rw [Finset.sum_image (fun r₁ _ r₂ _ h => by cases h; rfl), Finset.sum_congr rfl hrw, Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin K) : ((Finset.univ.erase ip).card : ℝ) ≤ (K : ℝ)) (by positivity)).trans_eq (by ring)
    have h2K : (K : ℝ) / (κ p) ^ 2 + (K : ℝ) / (κ p) ^ 2 ≤ 1 / κ p := by
      rw [← add_div, div_le_div_iff₀ (sq_pos_of_pos hκp) hκp]; nlinarith
    have hinv : 7 / κ p ≤ 16 / ((p : ℕ).totient : ℝ) := by
      have hφ_pos : (0 : ℝ) < ((p : ℕ).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hpp.pos
      rw [div_le_div_iff₀ hκp hφ_pos]
      linarith [hκh]
    have htot := (hunion _ _).trans (add_le_add ((hunion _ _).trans (add_le_add hbase hrow)) hcol)
    have hveq : ValidLoc p = (baseSet ∪ (Finset.univ.erase ip).image (fun c => ((0 : Fin 3), some (ip, c)))) ∪
        (Finset.univ.erase ip).image (fun r => ((1 : Fin 3), some (r, ip))) := rfl
    rw [hveq]
    exact htot.trans (by linarith [h2K, hinv, show (6 : ℝ) / κ p + 1 / κ p = 7 / κ p by ring])
  rw [hsum_eq]
  have hD2_nn : 0 ≤ D2_diag R W j y :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hS1_nn : 0 ≤ ∑ t ∈ Tj, (Ymarg R W j y t) ^ 2 / (∏ i : Fin K, κ (t i)) :=
    Finset.sum_nonneg fun t ht => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => by
      have ht' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      exact (hκ_pos _ (ht' i).1 (ht' i).2.2.1 (ht' i).2.2.2).le)
  have hS2_nn : 0 ≤ ∑ g ∈ GBox, ∏ rc : Fin K × Fin K, 1 / (κ (g rc)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  have hS3_nn : 0 ≤ ∑ l ∈ LBox, ∏ p : qall.primeFactors, locWt p (l p) :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun p _ => by
      have hpp := Nat.prime_of_mem_primeFactors p.2
      have := (hκ_pos p hpp.one_le hpp.squarefree (hqall_cop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors p.2))).le
      dsimp [locWt]; split_ifs <;> positivity
  refine hmain_tri.trans ?_
  have hcomb := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hdiag_bd (sq_nonneg C_z)) hGBox_le hS2_nn (by positivity))
    hLBox_le hS3_nn (by positivity)
  linarith [show C_z ^ 2 * (C_diag * D2_diag R W j y) * 2 * ((16 : ℝ) ^ qall.primeFactors.card / (qall.totient : ℝ)) =
    2 * C_diag * C_z ^ 2 * (16 : ℝ) ^ qall.primeFactors.card / (qall.totient : ℝ) * D2_diag R W j y by ring]

/-- Bound `|cLcm qt| ≤ 2 * 16 ^ ω(∏ qt) / φ(∏ qt) * D2_diag`. -/
lemma abs_cLcm_le {K R D : ℕ} (hR : 1 ≤ R) (hD10 : 10 ≤ D) (hKD : 32 * (K * K) + 16 * K ≤ D)
    (j : Fin K) (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TupleBox K R (TZPS.primorial D) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    {qt : Fin K → ℕ} (hqt : qt ∈ QTuple K (R ^ 2) (TZPS.primorial D) j) :
    |cLcm K R (TZPS.primorial D) j (lambdaOfY K R (TZPS.primorial D) y) qt| ≤
      2 * (16 : ℝ) ^ (∏ i : Fin K, qt i).primeFactors.card / ((∏ i : Fin K, qt i).totient : ℝ) *
        D2_diag R (TZPS.primorial D) j y := by
  have h := abstract_selberg_div_bound (ψ := fun n => (n : ℝ)) (κ := fun n => (n.totient : ℝ))
    (C_z := 1) (C_diag := 1) hR hD10 hKD zero_le_one zero_le_one
    (by simp) (by simp)
    (fun n hn _ _ => by exact_mod_cast hn)
    (fun n hn _ _ => by exact_mod_cast Nat.totient_pos.mpr hn)
    (fun a b _ _ _ _ hab => by exact_mod_cast Nat.totient_mul hab)
    (fun p _ _ => by linarith [show (0 : ℝ) ≤ (p.totient : ℝ) by positivity])
    (fun a b ha hb _ _ _ _ => inv_lcm_eq_sum_totient ha hb)
    j y (lambdaOfY K R (TZPS.primorial D) y) hy_nn hy_dec
    (fun s hs => by
      have hsf := Finset.mem_filter.mp hs
      have hs' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hsf.1).1
      rw [yMarg_int_eq j y hy_supp hsf.1 hsf.2, abs_mul, Finset.abs_prod, abs_of_nonneg (Ymarg_nonneg_pub j y hy_nn s)]
      have h1 : ∏ i : Fin K, |(ArithmeticFunction.moebius (s i) : ℝ) / ((s i).totient : ℝ)| =
          1 / ∏ i : Fin K, ((s i).totient : ℝ) := by
        rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin K))), ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hsq := moebius_sq_of_squarefree (hs' i).2.2.1
        have hm1 : |(ArithmeticFunction.moebius (s i) : ℝ)| = 1 := by
          nlinarith only [sq_abs (ArithmeticFunction.moebius (s i) : ℝ), hsq, abs_nonneg (ArithmeticFunction.moebius (s i) : ℝ)]
        rw [abs_div, hm1, abs_of_pos (by exact_mod_cast Nat.totient_pos.mpr (hs' i).1)]
      rw [h1]; linarith [show 1 / (∏ i : Fin K, ((s i).totient : ℝ)) * Ymarg R (TZPS.primorial D) j y s =
        1 * Ymarg R (TZPS.primorial D) j y s / (∏ i : Fin K, ((s i).totient : ℝ)) by ring])
    (by simp [D2_diag]) hqt
  simpa [cLcm] using h

/-- Bound `|cPhi qt| ≤ 12 * 16 ^ ω(∏ qt) / φ(∏ qt) * D2_diag`. -/
lemma abs_cPhi_le {K R D : ℕ} (hR : 1 ≤ R) (hD10 : 10 ≤ D) (hKD : 32 * (K * K) + 16 * K ≤ D)
    (j : Fin K) (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TupleBox K R (TZPS.primorial D) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    {qt : Fin K → ℕ} (hqt : qt ∈ QTuple K (R ^ 2) (TZPS.primorial D) j) :
    |cPhi K R (TZPS.primorial D) j (lambdaOfY K R (TZPS.primorial D) y) qt| ≤
      12 * (16 : ℝ) ^ (∏ i : Fin K, qt i).primeFactors.card / ((∏ i : Fin K, qt i).totient : ℝ) *
        D2_diag R (TZPS.primorial D) j y := by
  have h2W : 2 ∣ TZPS.primorial D := (primorial_props (by omega)).2.2
  have h := abstract_selberg_div_bound (ψ := fun n => (n.totient : ℝ)) (κ := fun n => (totient2 n : ℝ))
    (C_z := 2) (C_diag := 3 / 2) hR hD10 hKD (by norm_num) (by norm_num)
    (by simp) (by simp [totient2_one])
    (fun n hn _ _ => by exact_mod_cast Nat.totient_pos.mpr hn)
    (fun n _ _ hcop => by
      unfold totient2; exact_mod_cast Finset.prod_pos fun p hp => by
        have := gt_D_of_mem_primeFactors_coprime hcop hp; omega)
    (fun a b ha hb _ _ hab => by exact_mod_cast totient2_mul_coprime hab ha.ne_zero hb.ne_zero)
    (fun p hp hpD => by
      rw [Nat.totient_prime hp, totient2_prime hp]
      have h1 : (p - 1 : ℕ) ≤ 2 * (p - 2) := by omega
      have h2 : ((p - 1 : ℕ) : ℝ) ≤ 2 * ((p - 2 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith)
    (fun a b _ _ ha hb haW hbW => inv_totient_lcm_eq_sum_totient2 h2W ha hb haW hbW)
    j y (lambdaOfY K R (TZPS.primorial D) y) hy_nn hy_dec
    (fun s hs => by
      have hsf := Finset.mem_filter.mp hs
      have hs' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hsf.1).1
      have hpref_ne : (∏ i : Fin K, (ArithmeticFunction.moebius (s i) : ℝ) * (totient2 (s i) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero
          (by have := moebius_sq_of_squarefree (hs' i).2.2.1; intro h0; rw [h0] at this; norm_num at this)
          (by unfold totient2; exact_mod_cast (Finset.prod_pos fun p hp => by
                have := gt_D_of_mem_primeFactors_coprime (hs' i).2.2.2 hp; omega).ne')
      have heq : (∑ d ∈ (TupleBox K R (TZPS.primorial D)).filter (fun d => d j = 1 ∧ ∀ i : Fin K, s i ∣ d i),
            lambdaOfY K R (TZPS.primorial D) y d / (∏ i : Fin K, ((d i).totient : ℝ))) =
          zMarg R (TZPS.primorial D) j y s / (∏ i : Fin K, (ArithmeticFunction.moebius (s i) : ℝ) * (totient2 (s i) : ℝ)) := by
        unfold zMarg; exact (mul_div_cancel_left₀ _ hpref_ne).symm
      rw [heq, abs_div, Finset.abs_prod]
      have habs_p : ∏ i : Fin K, |(ArithmeticFunction.moebius (s i) : ℝ) * (totient2 (s i) : ℝ)| =
          ∏ i : Fin K, (totient2 (s i) : ℝ) := Finset.prod_congr rfl fun i _ => by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        have hsq := moebius_sq_of_squarefree (hs' i).2.2.1
        have hm1 : |(ArithmeticFunction.moebius (s i) : ℝ)| = 1 := by
          nlinarith only [sq_abs (ArithmeticFunction.moebius (s i) : ℝ), hsq, abs_nonneg (ArithmeticFunction.moebius (s i) : ℝ)]
        rw [hm1, one_mul]
      rw [habs_p]
      exact div_le_div_of_nonneg_right (abs_zMarg_le_two_Ymarg hR (by omega) (by omega) j y hy_supp hy_nn hy_dec hsf.1 hsf.2)
        (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
    (sum_Ymarg_sq_div_totient2_le hD10 (by omega) j y hy_nn hy_dec) hqt
  have h12 : (2 : ℝ) * (3 / 2 : ℝ) * 2 ^ 2 = 12 := by norm_num
  rw [h12] at h
  simpa [cPhi] using h

end

end MatomakiShao2017
