import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.PoolCover
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Squares
import Conjectures.Goldbach.Ogp03AmplitudeWindow.BrunTail

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp


structure Pack (z : Params) (H q h : ℕ) (A : ℝ) : Prop where
  fit : Fit z H
  ok : ∀ p ∈ z.sift A, p.Prime ∧ q.Coprime p ∧ ¬ p ∣ h ∧ ¬ p ∣ H

variable {z : Params} {H q h a T b k k' : ℕ} {A C : ℝ} {f g : ℕ → ℂ}

lemma Pack.good (r : Pack z H q h A) (hf : Raw f) (hg : Raw g) (S S' : Finset ℕ) :
    Good (z.sift A) (penalty z f g S) (penalty z g f S') q h := by
  intro p hp
  obtain ⟨hh,hc,hd,_⟩ := r.ok p hp
  exact ⟨hh,hc,hd,pen_bd hf z g S hh,pen_bd hg z f S' hh⟩

lemma Pack.nn (r : Pack z H q h A) (hf : Raw f) (hg : Raw g)
    (n : ℕ) (S S' : Finset ℕ) : 0 ≤ sieveWeight z (z.sift A) S S' f g h n :=
  prod_nonneg fun p hp => sub_nonneg.mpr (loc_bd (r.good hf hg S S') n p hp).2

def pairs (z : Params) (H k k' : ℕ) := sets z.κ H k ×ˢ sets z.κ H k'

def value (z : Params) (A : ℝ) (f g : ℕ → ℂ) (h n : ℕ) (u : Finset ℕ × Finset ℕ) :=
  sieveWeight z (z.sift A) u.1 u.2 f g h n

lemma Pack.bound (r : Pack z H q h A) (hf : Raw f) (hg : Raw g) (hk : 1 ≤ k) (hk' : 1 ≤ k')
    {n : ℕ} (hn : 0 < n) (hs : ¬ skip z g H k n) (ht : ¬ skip z f H k' (n+h)) :
    ‖f n * g (n+h)‖ ≤ (bad (z.sift A) n + bad (z.sift A) (n+h)) +
      ∑ u ∈ pairs z H k k', value z A f g h n u := by
  have hnn : ∀ u ∈ pairs z H k k', 0 ≤ value z A f g h n u :=
    fun _ _ => r.nn hf hg _ _ _
  have hf1 : ‖f n * g (n+h)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hf.1 n hn) (norm_nonneg _)).trans
      (by rw [one_mul]; exact hg.1 _ (by omega))
  by_cases h1 : simple (z.sift A) n
  · by_cases h2 : simple (z.sift A) (n+h)
    · have hp : ∀ p ∈ z.sift A, p.Prime ∧ ¬ p ∣ H :=
        fun p hp => ⟨(r.ok p hp).1,(r.ok p hp).2.2.2⟩
      obtain ⟨S,hS,hS'⟩ := r.fit.cover hk hp hs
      obtain ⟨U,hU,hU'⟩ := r.fit.cover hk' hp ht
      have hmem : (S,U) ∈ pairs z H k k' := mem_product.mpr ⟨hS,hU⟩
      rw [bad,bad,ite_eq_left h1,ite_eq_left h2,zero_add,zero_add]
      have hj := single_le_sum (f:=value z A f g h n) hnn hmem
      change sieveWeight z (z.sift A) S U f g h n ≤ _ at hj
      exact (point (z:=z) (P:=z.sift A) (h:=h) hf hg hn (fun p hp => ⟨(r.ok p hp).1,(r.ok p hp).2.2.1⟩)
        h1 h2 hS' hU').trans hj
    rw [bad,bad,ite_eq_left h1,ite_eq_right h2,zero_add]
    exact hf1.trans (le_add_of_nonneg_right (sum_nonneg hnn))
  rw [bad,ite_eq_right h1]
  exact hf1.trans ((le_add_of_nonneg_right (bad_nn _ _)).trans
    (le_add_of_nonneg_right (sum_nonneg hnn)))

def remnant (z : Params) (a T q b h H k k' : ℕ) (f g : ℕ → ℂ) :=
  ((ap a T q b).filter (fun n => ¬ skip z g H k n)).filter (fun n => ¬ skip z f H k' (n+h))

lemma Pack.sum (r : Pack z H q h A) (hf : Raw f) (hg : Raw g) (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (ha : 1 ≤ a) (hend : a+T+h ≤ H) (hA : 1 ≤ A) (hb : Big z C) :
    ‖∑ n ∈ remnant z a T q b h H k k' f g, f n * g (n+h)‖ ≤
      2 * (H * (2/z.L^A)) +
      ∑ u ∈ pairs z H k k', ∑ n ∈ ap a T q b, value z A f g h n u := by
  let V := remnant z a T q b h H k k' f g
  have hsub : V ⊆ ap a T q b := (filter_subset _ _).trans (filter_subset _ _)
  have hi : ∀ n ∈ V, 0 < n ∧ n+h ≤ H := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp (hsub hn)).1
    omega
  apply (norm_sum_le _ _).trans
  have hh := fun n (hn : n ∈ V) => r.bound hf hg hk hk' (hi n hn).1
    (mem_filter.mp (mem_filter.mp hn).1).2 (mem_filter.mp hn).2
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,sum_comm (s:=V) (t:=pairs z H k k')]
  refine add_le_add (bad_shift (hb.low hA) (fun p hp => ((in_sift hb.lp).mp hp).2.1.le) hi) ?_
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => r.nn hf hg n _ _)

end Ogp.Amp
