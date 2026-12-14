import Conjectures.Goldbach.Ogp00Piltz.Proof461Base

/- Uses the shifted smooth-part definitions of OurGoldbachProofs/anon-manuscript,
   aeb26a667, Apache-2.0, via Proof461Base. -/
open AllScalesEPSElliott Finset Filter
noncomputable section
namespace CL461
open scoped Classical

namespace LiftBlock

variable {l h m n d p : ℕ}

lemma period_dvd (hp : p.Prime) (hm : p ≤ m) : p^m ∣ period l m :=
  dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hm) m) (dvd_mul_left _ _)

lemma same_power (hm : norm m n) (hn : 0 < n) (hd : period l m ∣ d)
    (hp : p.Prime) (hpm : p ≤ m) : (n+d).factorization p = n.factorization p := by
  have hb : p^m ∣ d := dvd_trans (period_dvd hp hpm) hd
  have h1 : n.factorization p < m :=
    lt_of_not_ge (fun h => hm p hp hpm ((hp.pow_dvd_iff_le_factorization hn.ne').mpr h))
  have h2 : (n+d).factorization p < m := by
    apply lt_of_not_ge
    intro he
    exact hm p hp hpm ((Nat.dvd_add_left hb).mp
      ((hp.pow_dvd_iff_le_factorization (by omega : n+d ≠ 0)).mpr he))
  apply le_antisymm
  · rw [← hp.pow_dvd_iff_le_factorization hn.ne']
    exact (Nat.dvd_add_left ((Nat.pow_dvd_pow p h2.le).trans hb)).mp
      ((hp.pow_dvd_iff_le_factorization (by omega : n+d ≠ 0)).mpr le_rfl)
  · rw [← hp.pow_dvd_iff_le_factorization (by omega : n+d ≠ 0)]
    exact (Nat.dvd_add_left ((Nat.pow_dvd_pow p h1.le).trans hb)).mpr
      ((hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)

lemma same_smooth (hm : norm m n) (hn : 0 < n) (hd : period l m ∣ d) :
    smoothPartOn (shiftedPrimes m l h) (n+d) = smoothPartOn (shiftedPrimes m l h) n := by
  unfold smoothPartOn
  apply prod_congr
  · ext p
    rw [mem_inter,mem_inter]
    by_cases hq : p ∈ shiftedPrimes m l h
    · obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq).1
      have hd' : p ∣ d :=
        dvd_trans (dvd_pow_self p (show m ≠ 0 by have := hp.pos; omega))
          ((period_dvd hp hle).trans hd)
      simp only [Nat.mem_primeFactors,Nat.dvd_add_left hd']
      have hno := hn.ne'
      have hnd : n+d ≠ 0 := by omega
      tauto
    · simp [hq]
  · intro p hp
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp (mem_filter.mp (mem_inter.mp hp).2).1
    rw [same_power hm hn hd hp' hle]

lemma lift_mem {b : ℤ} {a : AC l h} {j : ℕ × ℕ} {t r : ℕ}
    (hm : l*h+2 ≤ m) (hc : n ∈ cell l h m b a j) (hr : r ∈ Ico t (2*t)) :
    n + r*period l m ∈ emp (t*period l m) l h m b a j := by
  obtain ⟨hb,hpat,hsm⟩ := mem_filter.mp hc
  obtain ⟨hn,ho,h1,h2⟩ := mem_filter.mp hb
  obtain ⟨hn0,hnM⟩ := mem_Icc.mp hn
  have hlt : n < period l m := lt_of_le_of_ne hnM (fun h => h1 2 Nat.prime_two (by omega)
    (h.symm ▸ period_dvd Nat.prime_two (by omega)))
  let d := r * period l m
  have hd : period l m ∣ d := dvd_mul_left _ _
  have hf (p : badPrimes l h) : p.val.Prime ∧ p.val ≤ m := by
    have hn' : p.val ∈ (l*h).primeFactors := p.property
    exact ⟨Nat.prime_of_mem_primeFactors hn',
      (Nat.le_of_mem_primeFactors hn').trans (by omega)⟩
  change n + d ∈ emp _ _ _ _ _ _ _
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,?_,?_,?_⟩
  · exact (Nat.mul_le_mul_right _ (mem_Ico.mp hr).1).trans (Nat.le_add_left _ _)
  · have hr' := Nat.mul_le_mul_right (period l m) (show r+1 ≤ 2*t from (mem_Ico.mp hr).2)
    rw [Nat.succ_mul, mul_assoc] at hr'
    unfold d
    omega
  · unfold ok
    have h0 : (d : ℤ) ≡ 0 [ZMOD (l:ℤ)] := Int.modEq_zero_iff_dvd.mpr
      (Int.natCast_dvd_natCast.mpr ((dvd_mul_right l _).trans hd))
    rw [Nat.cast_add]
    exact ((h0.add_left (n:ℤ)).trans (by rw [add_zero]; exact ho))
  · rw [← hpat]
    unfold pat
    apply Prod.ext
    · funext p
      exact same_power h1 hn0 hd (hf p).1 (hf p).2
    · funext p
      change (n+d+h).factorization p.val = _
      rw [add_right_comm]
      exact same_power h2 (by omega) hd (hf p).1 (hf p).2
  · rw [← hsm]
    unfold shiftedSmoothPair
    rw [add_right_comm n d h,same_smooth h1 hn0 hd,same_smooth h2 (by omega) hd]

end LiftBlock

theorem lift (l h m : ℕ) (b : ℤ) (hl : 1 ≤ l) (hh : 1 ≤ h) (hm : l*h+2 ≤ m)
    (a : AC l h) (j : ℕ × ℕ) (K : ℕ) :
    ∃ N : ℕ, K ≤ N ∧ ((cell l h m b a j).card:ℝ) / period l m ≤
      ((emp N l h m b a j).card:ℝ) / N := by
  let t := K+1
  let M := period l m
  let C := cell l h m b a j
  have hM : 0 < M := Nat.mul_pos hl (pow_pos (Nat.factorial_pos _) _)
  have ht : 0 < t := Nat.succ_pos _
  have htM : K ≤ t*M := (Nat.le_succ K).trans (Nat.le_mul_of_pos_right t hM)
  refine ⟨t*M,htM,?_⟩
  have hd : (C ×ˢ Ico t (2*t)).card ≤ (emp (t*M) l h m b a j).card := by
    refine card_le_card_of_injOn (fun x => x.1 + x.2*M) ?_ ?_
    · intro x hx
      obtain ⟨hn,hr⟩ := mem_product.mp hx
      exact LiftBlock.lift_mem hm hn hr
    · rintro ⟨n,r⟩ hx ⟨n',r'⟩ hy he
      have rng {v : ℕ} (hv : v ∈ C) : 1 ≤ v ∧ v ≤ M :=
        mem_Icc.mp (mem_filter.mp (mem_filter.mp hv).1).1
      have hn : 1 ≤ n ∧ n ≤ M := rng (mem_product.mp hx).1
      have hn' : 1 ≤ n' ∧ n' ≤ M := rng (mem_product.mp hy).1
      change n + r*M = n' + r'*M at he
      have hrr : r = r' := by
        rcases lt_trichotomy r r' with hr | hr | hr
        · have hb := Nat.mul_le_mul_right M (show r + 1 ≤ r' from hr)
          rw [Nat.succ_mul] at hb
          omega
        · exact hr
        · have hb := Nat.mul_le_mul_right M (show r' + 1 ≤ r from hr)
          rw [Nat.succ_mul] at hb
          omega
      subst r'
      exact Prod.ext (Nat.add_right_cancel he) rfl
  rw [card_product, Nat.card_Ico, show 2*t-t = t by omega] at hd
  have hreal : (C.card : ℝ) * t ≤ (emp (t*M) l h m b a j).card := by exact_mod_cast hd
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  change (C.card:ℝ)/M ≤ (↑(emp (t*M) l h m b a j).card:ℝ)/↑(t*M)
  rw [Nat.cast_mul,div_le_div_iff₀ hp (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hreal hp.le

end CL461
end
