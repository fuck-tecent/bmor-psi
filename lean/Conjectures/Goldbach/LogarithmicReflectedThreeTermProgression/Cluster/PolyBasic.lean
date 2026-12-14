import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Poly

/- Derived from FixedDiameterClusterPowerExceptions.PolyBasic in the same project. -/

namespace FixedCluster
open Finset

theorem rp_dvd {p : ℕ} {u : ℤ} (hp : 2 ≤ p) (h : (p:ℤ) ∣ u) : rp p u = -1 := by
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [rp, ite_eq_left h, div_eq_iff (by linarith : (p : ℝ) - 1 ≠ 0)]
  ring

theorem rp_not_dvd {p : ℕ} {u : ℤ} (h : ¬ (p:ℤ) ∣ u) : rp p u = 1 / ((p:ℝ) - 1) := by
  rw [rp, ite_eq_right h, sub_zero]

theorem abs_rp_le {p : ℕ} (hp : 2 ≤ p) (u : ℤ) : |rp p u| ≤ 1 := by
  by_cases h : (p : ℤ) ∣ u
  · rw [rp_dvd hp h, abs_neg, abs_one]
  · have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hp' : 0 < (p : ℝ) - 1 := by linarith
    rw [rp_not_dvd h, abs_of_pos (by positivity), div_le_iff₀ hp']
    linarith

theorem abs_mon_le (d : ℕ) (h : ℕ → ℤ) (n : ℤ) : |mon d h n| ≤ 1 := by
  rw [mon, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _)
    fun _ hp => abs_rp_le (Nat.prime_of_mem_primeFactors hp).two_le _

theorem mon_periodic (d : ℕ) (h : ℕ → ℤ) : Function.Periodic (mon d h) (d : ℤ) := by
  intro n
  refine prod_congr rfl fun p hp => ?_
  have hd : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
  simp only [rp, add_sub_right_comm n (d : ℤ), dvd_add_left hd]

theorem Atomic.periodic {d : ℕ} {A : Finset ℤ} {B : ℝ} {F : ℤ → ℝ}
    (hF : Atomic d A B F) : Function.Periodic F (d : ℤ) := by
  obtain ⟨ι, s, c, h, -, -, hF⟩ := hF
  intro n
  rw [hF, hF]
  exact sum_congr rfl fun i _ => by rw [mon_periodic d (h i) n]

theorem Atomic.abs_le {d : ℕ} {A : Finset ℤ} {B : ℝ} {F : ℤ → ℝ}
    (hF : Atomic d A B F) (n : ℤ) : |F n| ≤ B := by
  obtain ⟨ι, s, c, h, -, hc, hF⟩ := hF
  rw [hF]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans hc)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_mon_le d (h i) n)

theorem Atomic.reflect {d : ℕ} {A : Finset ℤ} {B : ℝ} {F : ℤ → ℝ}
    (hF : Atomic d A B F) (t : ℤ) :
    Atomic d (A.image (fun a => t - a)) B (fun n => F (t - n)) := by
  obtain ⟨ι, s, c, h, hh, hc, hF⟩ := hF
  refine ⟨ι, s, c, fun i p => t - h i p, fun i hi p hp => mem_image_of_mem _ (hh i hi p hp),
    hc, fun n => ?_⟩
  dsimp only
  rw [hF]
  refine sum_congr rfl fun i _ => congrArg (c i * ·) ?_
  refine prod_congr rfl fun p _ => ?_
  rw [show t - n - h i p = -(n - (t - h i p)) by ring]
  simp only [rp, dvd_neg]

theorem Poly.reflect {D Z : ℕ} {A : Finset ℤ} {C ε : ℝ} {f : ℤ → ℝ}
    (hf : Poly D Z A C ε f) (t : ℤ) :
    Poly D Z (A.image (fun a => t - a)) C ε (fun n => f (t - n)) := by
  obtain ⟨c, F, hc, hF, hf⟩ := hf
  exact ⟨c, fun d n => F d (t - n), hc, fun d hd => (hF d hd).reflect t, fun n => hf (t - n)⟩

theorem pf_prod {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hs

theorem prod_mem_ds {D Z : ℕ} {s : Finset ℕ} (hs : s ⊆ (Nat.primesLE Z).filter (D<·))
    (hn : s.Nonempty) (hle : ∏ p ∈ s, p ≤ Z) : (∏ p ∈ s, p) ∈ ds D Z := by
  have hp := pf_prod (s := s) fun _ hu => Nat.prime_of_mem_primesLE (mem_filter.mp (hs hu)).1
  obtain ⟨p, hps⟩ := hn
  obtain ⟨hpp, hpd, hne⟩ := Nat.mem_primeFactors.mp (hp.symm ▸ hps : p ∈ (∏ q ∈ s, q).primeFactors)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.two_le.trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hpd), hle⟩, ?_, ?_⟩
  · simpa only [hp] using Nat.squarefree_prod_primeFactors (∏ q ∈ s, q)
  · refine Nat.coprime_of_dvd fun q hq hq' hw => ?_
    have ha := Nat.mem_primeFactors.mpr ⟨hq, hq', hne⟩
    rw [hp] at ha
    have hb := Nat.mem_primeFactors.mpr ⟨hq, hw, primorial_ne_zero D⟩
    rw [primeFactors_primorial] at hb
    exact (mem_filter.mp (hs ha)).2.not_ge (Nat.mem_primesLE.mp hb).1

theorem pf_subset_of_mem_ds {D Z d : ℕ} (hd : d ∈ ds D Z) :
    d.primeFactors ⊆ (Nat.primesLE Z).filter (D<·) := by
  obtain ⟨h, -, hc⟩ := mem_filter.mp hd
  intro p hp
  obtain ⟨hpp, hpd, hne⟩ := Nat.mem_primeFactors.mp hp
  refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hne)
    hpd).trans (mem_Icc.mp h).2, hpp⟩, ?_⟩
  by_contra! h'
  have hw : p ∈ (primorial D).primeFactors := by
    rw [primeFactors_primorial]
    exact Nat.mem_primesLE.mpr ⟨h', hpp⟩
  exact Nat.not_coprime_of_dvd_of_dvd hpp.one_lt hpd (Nat.mem_primeFactors.mp hw).2.1 hc

theorem pow_card_le_of_mem_ds {D Z d : ℕ} {C : ℝ} (hd : d ∈ ds D Z)
    (hC : 0 ≤ C) (hCD : C ≤ D) : C ^ d.primeFactors.card ≤ (d:ℝ) := by
  calc
    _ = ∏ _p ∈ d.primeFactors, C := (prod_const _).symm
    _ ≤ ∏ p ∈ d.primeFactors, (p : ℝ) :=
      prod_le_prod₀ (fun _ _ => hC) fun _ hp =>
        hCD.trans (Nat.cast_le.mpr (mem_filter.mp (pf_subset_of_mem_ds hd hp)).2.le)
    _ = _ := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2.1]

end FixedCluster
