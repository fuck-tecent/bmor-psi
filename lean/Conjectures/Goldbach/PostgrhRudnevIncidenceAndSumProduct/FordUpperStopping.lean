import Mathlib.Data.Nat.MaxPrimeFac
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpperRoughWindow

namespace Conjectures.Goldbach.Ford

open Finset

private theorem factor_split (v : ℕ) (hv : Squarefree v) {p : ℕ} (hp : p.Prime)
    (hq : p < v.maxPrimeFac) :
    ∃ e b : ℕ, e*b = v ∧ 0 < e ∧ p ≤ b ∧ e.maxPrimeFac ≤ p ∧
      ∀ q : ℕ, q.Prime → q ∣ b → p < q := by
  let E := v.primeFactors.filter (fun q => q ≤ p)
  let B := v.primeFactors.filter (fun q => ¬ q ≤ p)
  let e := ∏ q ∈ E, q
  let b := ∏ q ∈ B, q
  have hE (q : ℕ) (h : q ∈ E) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hB (q : ℕ) (h : q ∈ B) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have he : 0 < e := prod_pos (fun q h => (hE q h).pos)
  have hb : 0 < b := prod_pos (fun q h => (hB q h).pos)
  have hpfE : e.primeFactors = E := Nat.primeFactors_prod hE
  have hpfB : b.primeFactors = B := Nat.primeFactors_prod hB
  have hv1 : 1 < v := Nat.one_lt_maxPrimeFac_iff.mp (hp.one_lt.trans hq)
  have hmem : v.maxPrimeFac ∈ B := mem_filter.mpr
    ⟨(Nat.mem_primeFactors_of_ne_zero hv.ne_zero).mpr ⟨Nat.prime_maxPrimeFac_of_one_lt hv1, Nat.maxPrimeFac_dvd⟩,
      hq.not_ge⟩
  refine ⟨e, b, ?_, he, ?_, ?_, ?_⟩
  · exact (prod_filter_mul_prod_filter_not _ _ _).trans (Nat.prod_primeFactors_of_squarefree hv)
  · exact hq.le.trans (Nat.le_of_dvd hb (dvd_prod_of_mem id hmem))
  · by_cases he1 : 1 < e
    · apply (Nat.maxPrimeFac_le_iff he1).mpr
      intro q hpr hd
      have h := (Nat.mem_primeFactors_of_ne_zero he.ne').mpr ⟨hpr, hd⟩
      rw [hpfE] at h
      exact (mem_filter.mp h).2
    · have : e = 1 := by omega
      simpa [this] using hp.one_lt.le
  · intro q hpr hd
    have h := (Nat.mem_primeFactors_of_ne_zero hb.ne').mpr ⟨hpr, hd⟩
    rw [hpfB] at h
    exact lt_of_not_ge (mem_filter.mp h).2

private theorem real_log_window {d p a : ℕ} {t : ℝ} (ht : 0 < t) (hp : 0 < p)
    (hd : d ∈ a.divisors) (hl : t < (d:ℝ)*p) (hh : (d:ℝ)*p ≤ 2*t) :
    Real.log (t/p) ∈ divisorWindows a := by
  have hd' : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hl' := Real.log_lt_log ht hl
  have hh' := Real.log_le_log (mul_pos hd' hp') hh
  rw [Real.log_mul hd'.ne' hp'.ne'] at hl' hh'
  rw [Real.log_mul (by norm_num) ht.ne'] at hh'
  apply Set.mem_iUnion₂.mpr
  refine ⟨d, hd, ?_⟩
  change Real.log d - Real.log 2 ≤ Real.log (t/p) ∧ Real.log (t/p) < Real.log d
  rw [Real.log_div ht.ne' hp'.ne']
  constructor <;> linarith

/-- Stop at the smaller of the largest prime factors in the two sides of a rectangle. -/
theorem stopping_prime_witness {u v : ℕ} {t : ℝ} (ht : 0 < t) (hu : 1 < u)
    (hlo : t < u) (hhi : (u:ℝ) ≤ 2*t)
    (hs : Squarefree (u*v)) (hord : u.maxPrimeFac < v.maxPrimeFac) :
    ∃ a p b : ℕ, a*p*b = u*v ∧ Squarefree a ∧ a.maxPrimeFac ≤ p ∧
      p.Prime ∧ (p:ℝ) ≤ 2*t ∧ t/a ≤ p ∧ Real.log (t/p) ∈ divisorWindows a ∧
      p ≤ b ∧ ∀ q : ℕ, q.Prime → q ∣ b → p < q := by
  let p := u.maxPrimeFac
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hu
  obtain ⟨e,b,heb,he,hpb,hep,hb⟩ := factor_split v (Nat.squarefree_mul_iff.mp hs).2.2 hp hord
  let d := u / p
  have hd : d*p = u := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hd; omega)
  let a := d*e
  have ha : 0 < a := Nat.mul_pos hd0 he
  have heq : a*p*b = u*v := by
    change d*e*p*b = u*v
    rw [show d*e*p*b = (d*p)*(e*b) by ring, hd, heb]
  have hsf : Squarefree a := hs.squarefree_of_dvd (heq ▸ dvd_mul_of_dvd_left (dvd_mul_right a p) b)
  have hdu : d ∣ u := ⟨p, hd.symm⟩
  have hda : d ≤ a := by simpa [a] using Nat.mul_le_mul_left d he
  have hdp : d.maxPrimeFac ≤ p := by
    by_cases h : 1 < d
    · exact Nat.le_maxPrimeFac (by omega : u ≠ 0) (Nat.prime_maxPrimeFac_of_one_lt h) (Nat.maxPrimeFac_dvd.trans hdu)
    · have : d = 1 := by omega
      simpa [this] using hp.one_lt.le
  have hlog := real_log_window ht hp.pos (Nat.mem_divisors.mpr ⟨dvd_mul_right d e, ha.ne'⟩)
    (show t < (d:ℝ)*p by exact_mod_cast hd ▸ hlo) (show (d:ℝ)*p ≤ 2*t by exact_mod_cast hd ▸ hhi)
  refine ⟨a,p,b,heq,hsf,?_,hp,?_,?_,hlog,hpb,hb⟩
  · simpa [a, Nat.maxPrimeFac_mul hd0.ne' he.ne'] using max_le hdp hep
  · exact le_trans (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < u) (Nat.maxPrimeFac_dvd (n := u))) hhi
  · apply (div_le_iff₀ (by exact_mod_cast ha : (0:ℝ) < a)).mpr
    have hnat : u ≤ p*a := by rw [← hd, Nat.mul_comm p a]; exact Nat.mul_le_mul_right p hda
    exact hlo.le.trans (by exact_mod_cast hnat)

noncomputable def stoppingCofactors (X : ℕ) (t : ℝ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter (fun a => Squarefree a ∧ (a.maxPrimeFac:ℝ) ≤ 2*t)

private noncomputable def stoppingCut (t : ℝ) (a : ℕ) := max 2 (max (a.maxPrimeFac:ℝ) (t/a))

private noncomputable def stoppingPrimes (X : ℕ) (t : ℝ) (a : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter (fun p : ℕ => p.Prime ∧ stoppingCut t a ≤ p ∧
    Real.log (t/p) ∈ divisorWindows a)

private noncomputable def stoppingTails (X a p : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter (fun b : ℕ => p ≤ b ∧ a*p*b ≤ X ∧ ∀ q : ℕ, q.Prime → q ∣ b → p < q)

noncomputable def stoppingLayer (X : ℕ) (t : ℝ) : Finset ℕ :=
  (stoppingCofactors X t).biUnion fun a => (stoppingPrimes X t a).biUnion fun p =>
    (stoppingTails X a p).image fun b => a*p*b

theorem mem_stoppingLayer {u v X : ℕ} {t : ℝ} (ht : 1 ≤ t) (hlo : t < u) (hhi : (u:ℝ) ≤ 2*t)
    (hs : Squarefree (u*v)) (hX : u*v ≤ X) (hord : u.maxPrimeFac < v.maxPrimeFac) :
    u*v ∈ stoppingLayer X t := by
  classical
  have hu : 1 < u := by exact_mod_cast ht.trans_lt hlo
  obtain ⟨a,p,b,heq,hsf,hap,hpr,hpt,htp,hw,hpb,hb⟩ :=
    stopping_prime_witness (by linarith) hu hlo hhi hs hord
  have hcap : a*p*b ≤ X := heq ▸ hX
  have ha0 := Nat.pos_of_ne_zero hsf.ne_zero
  have hb0 : 0 < b := hpr.pos.trans_le hpb
  have haX : a ≤ X := le_trans (Nat.le_mul_of_pos_right a hpr.pos)
    ((Nat.le_mul_of_pos_right (a*p) hb0).trans hcap)
  have hpX : p ≤ X := (Nat.le_mul_of_pos_left p ha0).trans ((Nat.le_mul_of_pos_right (a*p) hb0).trans hcap)
  have hbX : b ≤ X := (Nat.le_mul_of_pos_left b (Nat.mul_pos ha0 hpr.pos)).trans hcap
  refine mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha0,haX⟩,
    hsf, le_trans (by exact_mod_cast hap) hpt⟩, ?_⟩
  refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,hpX⟩,
    hpr, max_le (by exact_mod_cast hpr.two_le) (max_le (by exact_mod_cast hap) htp), hw⟩, ?_⟩
  exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_Icc.mpr ⟨hb0,hbX⟩, hpb, hcap, hb⟩, heq⟩

/-- Count a stopped layer by the divisor-window mass with the logarithmic denominator. -/
theorem stopping_layer_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (t : ℝ), 0 < t →
      ((stoppingLayer X t).card : ℝ) ≤ C*X * ∑ a ∈ stoppingCofactors X t,
        windowLength a / a / (Real.log (max 2 (max (a.maxPrimeFac:ℝ) (t/a))))^2 := by
  classical
  obtain ⟨C,hC,H⟩ := rough_prime_window_count
  refine ⟨C,hC,?_⟩
  intro X t ht
  let A := stoppingCofactors X t
  let P := stoppingPrimes X t
  let B := stoppingTails X
  have hh : (stoppingLayer X t).card ≤ ∑ a ∈ A, ∑ p ∈ P a, (B a p).card := by
    apply (card_biUnion_le (s := A) (t := fun a => (P a).biUnion (fun p => (B a p).image (fun b => a*p*b)))).trans
    apply sum_le_sum
    intro a _
    exact (card_biUnion_le (s := P a) (t := fun p => (B a p).image (fun b => a*p*b))).trans
      (sum_le_sum (fun p _ => card_image_le))
  have hreal := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast at hreal
  apply hreal.trans
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  have ha0 : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
  have har : (0:ℝ) < a := by exact_mod_cast ha0
  have hN : 0 ≤ (X:ℝ)/a := by positivity
  have h := H a (P a) (B a) t (stoppingCut t a) (X/a) ht (le_max_left _ _) hN
    (fun p hp => (mem_filter.mp hp).2) (by
      intro p hp b hb
      obtain ⟨hpb, hcap, hrough⟩ := (mem_filter.mp hb).2
      refine ⟨hpb, ?_, hrough⟩
      apply (le_div_iff₀ har).mpr
      exact_mod_cast (show p*b*a ≤ X by simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hcap))
  apply h.trans
  dsimp only [stoppingCut]
  apply le_of_eq
  ring

end Conjectures.Goldbach.Ford
