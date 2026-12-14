import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.GeometricDefs

/-!
Removing a prime divisor of a squarefree integer preserves admissibility.
For a decreasing weight, the mass of all removed multiples of p therefore
costs at most the total mass divided by p - 1.
-/

noncomputable section
namespace FixedCluster.Gain
open Finset

variable {D W R V K X p : ℕ} {f g : ℕ → ℝ} {ε : ℝ}

theorem domain {a : ℕ} (ha : a ∈ gDomain W R) :
    (1 ≤ a ∧ a ≤ R) ∧ Squarefree a ∧ a.Coprime W := by
  simpa only [gDomain,mem_filter,mem_Icc] using ha

private theorem remove_prime (hp : p.Prime) (hf : ∀ a, 0 ≤ f a) (ha : Antitone f) :
    (∑ n ∈ gDomain W R with p ∣ n, f n / (n.totient:ℝ)) ≤
      1 / ((p:ℝ)-1) * ∑ n ∈ gDomain W R, f n / (n.totient:ℝ) := by
  let s := (gDomain W R).filter fun n => p ∣ n
  let t := s.image fun n => n / p
  have data (n : ℕ) (hn : n ∈ s) :
      n / p ∈ gDomain W R ∧ p.Coprime (n/p) ∧ p * (n/p) = n := by
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨⟨hn1,hnR⟩,hs,hc⟩ := domain hn
    have he := Nat.mul_div_cancel' hd
    have hs' := Nat.squarefree_mul_iff.mp (he.symm ▸ hs : Squarefree (p*(n/p)))
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hd) hp.pos,
      (Nat.div_le_self _ _).trans hnR⟩,hs'.2.2,?_⟩,hs'.1,he⟩
    exact hc.of_dvd_left ⟨p,(Nat.div_mul_cancel hd).symm⟩
  have inj : Set.InjOn (fun n : ℕ => n/p) s := by
    intro n hn m hm e
    exact (data n hn).2.2.symm.trans ((congrArg (p*·) e).trans (data m hm).2.2)
  have sub : t ⊆ gDomain W R := by
    intro a h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    exact (data n hn).1
  have hpos : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  calc
    _ ≤ 1 / ((p:ℝ)-1) * ∑ n ∈ t, f n / (n.totient:ℝ) := by
      rw [sum_image inj, mul_sum]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨_,hc,he⟩ := data n hn
      have eq : (n.totient:ℝ) = ((p:ℝ)-1)*((n/p).totient:ℝ) := by
        have h := Nat.totient_mul hc
        rw [he, Nat.totient_prime hp] at h
        rw [h, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      rw [eq]
      calc
        _ ≤ f (n/p) / (((p:ℝ)-1)*((n/p).totient:ℝ)) :=
          div_le_div_of_nonneg_right (ha (Nat.div_le_self _ _)) (by positivity)
        _ = _ := by rw [← mul_div_mul_comm, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub fun n _ _ => div_nonneg (hf n) (Nat.cast_nonneg _))
      (by positivity)

def Tail (D K X : ℕ) (ε : ℝ) : Prop :=
  ∀ V : ℕ, V ≠ 0 → V ≤ X^K →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ D < p ∧ p ∣ V) →
      (∑ p ∈ S, 1 / ((p : ℝ) - 1)) ≤ ε

theorem coprime_loss (h : Tail D K X ε) (hV : V ≠ 0) (hVX : V ≤ X^K)
    (hf : ∀ a, 0 ≤ f a) (ha : Antitone f) (R : ℕ) :
    (∑ n ∈ gDomain (primorial D) R with ¬ n.Coprime V, f n / (n.totient:ℝ)) ≤
      ε * ∑ n ∈ gDomain (primorial D) R, f n / (n.totient:ℝ) := by
  let S := V.primeFactors.filter (D < ·)
  let F (n : ℕ) := f n / (n.totient:ℝ)
  have F0 (n) : 0 ≤ F n := div_nonneg (hf n) (Nat.cast_nonneg _)
  have hs : (∑ p ∈ S, 1 / ((p:ℝ)-1)) ≤ ε := by
    refine h V hV hVX S ?_
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp,hd,Nat.dvd_of_mem_primeFactors hp⟩
  calc
    _ ≤ ∑ n ∈ gDomain (primorial D) R, ∑ p ∈ S, if p ∣ n then F n else 0 := by
      rw [sum_filter]
      refine sum_le_sum fun n hn => ?_
      have hp0 (p : ℕ) (_ : p ∈ S) : 0 ≤ if p ∣ n then F n else 0 :=
        ite_nonneg (F0 n) le_rfl
      split
      next hc =>
        obtain ⟨p,hp,hpn,hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
        have hpd : D < p := by
          by_contra! he
          exact Nat.Prime.not_coprime_iff_dvd.mpr
            ⟨p,hp,hpn,hp.dvd_primorial_iff.mpr he⟩ (domain hn).2.2
        have hpS : p ∈ S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpv,hV⟩,hpd⟩
        exact (ite_eq_left hpn : (if p ∣ n then F n else 0) = F n).symm.le.trans
          (single_le_sum hp0 hpS)
      next => exact sum_nonneg hp0
    _ ≤ (∑ p ∈ S, 1 / ((p:ℝ)-1)) * ∑ n ∈ gDomain (primorial D) R, F n := by
      rw [sum_comm, sum_mul]
      refine sum_le_sum fun p hp => ?_
      rw [← sum_filter]
      exact remove_prime (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) hf ha
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (sum_nonneg fun n _ => F0 n)

end FixedCluster.Gain
