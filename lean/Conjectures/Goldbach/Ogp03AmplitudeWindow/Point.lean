import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Density

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp


def simple (P : Finset ℕ) (n : ℕ) := ∀ p ∈ P, ¬ p^2 ∣ n

def divnorm (f : ℕ → ℂ) (n p : ℕ) : ℝ := if p ∣ n then ‖f p‖ else 1

lemma divnorm_nn (f : ℕ → ℂ) (n p : ℕ) : 0 ≤ divnorm f n p := by
  unfold divnorm
  split <;> positivity

lemma raw_prod {f : ℕ → ℂ} (hf : Raw f) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {n : ℕ} (hn : 0 < n) (hs : simple P n) :
    ‖f n‖ ≤ ∏ p ∈ P, divnorm f n p := by
  induction P using Finset.induction_on generalizing n with
  | empty => rw [prod_empty];exact hf.1 n hn
  | @insert p S hps ih =>
    have hp' := hp p (mem_insert_self ..)
    have hpr : ∀ q ∈ S, Nat.Prime q := fun q hq => hp _ (mem_insert_of_mem hq)
    rw [prod_insert hps]
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm := Nat.pos_of_mul_pos_left hn
      have hcop : p.Coprime m := hp'.coprime_iff_not_dvd.mpr fun hpm =>
        hs p (mem_insert_self ..) (by rw [sq];exact Nat.mul_dvd_mul_left p hpm)
      have hs' : simple S m := fun q hq hd =>
        hs q (mem_insert_of_mem hq) (dvd_mul_of_dvd_right hd p)
      have he : (∏ q ∈ S, divnorm f (p*m) q) = ∏ q ∈ S, divnorm f m q := by
        refine prod_congr rfl fun q hq => ?_
        have hc := (Nat.coprime_primes (hpr q hq) hp').mpr (by rintro rfl;exact hps hq)
        have hd' : q ∣ p*m ↔ q ∣ m :=
          ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h p⟩
        simp only [divnorm,hd']
      rw [hf.2 p m hp'.pos hm hcop,norm_mul,he,show divnorm f (p*m) p = ‖f p‖ from
        ite_eq_left (dvd_mul_right _ _)]
      exact mul_le_mul_of_nonneg_left (ih hpr hm hs') (norm_nonneg _)
    rw [show divnorm f n p = 1 from ite_eq_right hd,one_mul]
    exact ih hpr hn (fun q hq => hs q (mem_insert_of_mem hq))

def Avoid (z : Params) (g : ℕ → ℂ) (P S : Finset ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ P, p ∣ n → z.forced g → z.band p → p ∈ S

lemma avoid_eq {z : Params} {g : ℕ → ℂ} {P S : Finset ℕ} {n : ℕ}
    (ha : Avoid z g P S n) (f : ℕ → ℂ) {p : ℕ} (hp : p ∈ P) (hd : p ∣ n) :
    penalty z f g S p = 1-‖f p‖ :=
  ite_eq_right fun h => h.2.2 (ha p hp hd h.1 h.2.1)

def sieveWeight (z : Params) (P S T : Finset ℕ) (f g : ℕ → ℂ) (h n : ℕ) :=
  ∏ p ∈ P, (1 - loc (penalty z f g S) (penalty z g f T) h n p)

lemma point {z : Params} {f g : ℕ → ℂ} (hf : Raw f) (hg : Raw g)
    {P S T : Finset ℕ} {n h : ℕ} (hn : 0 < n)
    (hp : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ h) (hs : simple P n) (ht : simple P (n+h))
    (ha : Avoid z g P S n) (hb : Avoid z f P T (n+h)) :
    ‖f n * g (n+h)‖ ≤ sieveWeight z P S T f g h n := by
  have hpr := fun p h => (hp p h).1
  rw [norm_mul]
  refine (mul_le_mul (raw_prod hf P hpr hn hs)
    (raw_prod hg P hpr (by omega) ht) (norm_nonneg _)
    (prod_nonneg fun p _ => divnorm_nn f n p)).trans ?_
  rw [← prod_mul_distrib]
  refine le_of_eq (prod_congr rfl fun p hpp => ?_)
  by_cases hd : p ∣ n
  · have hh : ¬ p ∣ n+h := fun hpn => (hp p hpp).2 ((Nat.dvd_add_right hd).mp hpn)
    simp [loc,divnorm,hd,hh,avoid_eq ha f hpp hd]
  by_cases hh : p ∣ n+h
  · simp [loc,divnorm,hd,hh,avoid_eq hb g hpp hh]
  simp [loc,divnorm,hd,hh]
end Ogp.Amp
