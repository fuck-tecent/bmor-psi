import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JAP
open Real Finset RootPrime Filter
open scoped Classical
noncomputable section
namespace JT
variable {x : ℝ} {p : ℕ} {t : Finset ℕ}

lemma apall (hx : 16≤x) (hp : p∈A x) : ((A x).card:ℝ) ≤ 66000*x/log x := by
  have ht : ∅∈small x := by
    have hu : 1≤√x := by nlinarith [sq_sqrt (show 0≤x by linarith),sqrt_nonneg x]
    simpa [small,D] using hu
  simpa [colset,D] using ap hx hp ht

lemma col (hx : 16≤x) (hp : p∈A x) (ht : t∈small x) :
    (∑ q ∈ (A x).erase p, if D t∣Nat.dist p q then w t else 0) ≤
    (66000*x/log x)*(w t/((D t).totient:ℝ)) := by
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have hh := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card
    (filter_subset_filter (fun q => D t∣Nat.dist p q) (erase_subset p (A x))))).trans (ap hx hp ht)
  apply (mul_le_mul_of_nonneg_right hh (wn t)).trans_eq
  ring

def cA : ℝ := 66000*(K+J)

lemma line (hx : 16≤x) (hp : p ∈ A x) :
    (∑ q ∈ (A x).erase p, H (Nat.dist p q)) ≤ cA*x/log x := by
  have hx' : 1<x := by linarith
  have h0 : 0<x := by linarith
  have h1 (q : ℕ) (hq : q ∈ (A x).erase p) :
      H (Nat.dist p q) ≤ K + ∑ t ∈ small x, if D t ∣ Nat.dist p q then w t else 0 := by
    obtain ⟨hn,hq⟩ := mem_erase.mp hq
    have h1 := (mem_Icc.mp (mem_filter.mp hp).1).2
    have h2 := (mem_Icc.mp (mem_filter.mp hq).1).2
    apply RootPrime.control
    · unfold Nat.dist
      omega
    exact (Nat.cast_le.mpr (by unfold Nat.dist;omega : Nat.dist p q≤⌊x⌋₊)).trans
      (Nat.floor_le (by positivity))
  apply (sum_le_sum h1).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  rw [show cA*x/log x = 66000*x/log x*K + 66000*x/log x*J by unfold cA; ring]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card (erase_subset p (A x)))).trans
      (apall hx hp)) (by unfold K;positivity)
  apply (sum_le_sum (fun t ht => col hx hp ht)).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_cost x) (by have := log_pos hx';positivity)

def nbr (p : ℕ) := (A (2*p)).erase p
def mass (p : ℕ) := 1+∑ q∈nbr p, H (Nat.dist p q)
lemma hn (n : ℕ) : 0≤H n := prod_nonneg fun _ _ => by positivity
lemma one_mass (p : ℕ) : 1 ≤ mass p := le_add_of_nonneg_right (sum_nonneg fun _ _ => hn _)
lemma ca_pos : 0<cA := by unfold cA K J; positivity

lemma dyadic (hp : p.Prime) (h0 : 16≤(p:ℝ)) : mass p ≤ 1 + cA*(2*p)/log (2*p) := by
  have hh : p∈A (2*p) := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,Nat.le_floor (by linarith)⟩,
    hp,by linarith⟩
  exact add_le_add_right (line (by linarith) hh) _

open Chebyshev

lemma theta_gap : ∀ᶠ z : ℝ in atTop, z/4≤theta z - theta (z/2) := by
  have hq : Tendsto (fun z : ℝ => z/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    tendsto_theta_div_atTop.eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8 < 1)),
    (tendsto_theta_div_atTop.comp hq).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<5/4))] with z hz ha hb
  change 7/8 < theta z/z at ha
  change theta (z/2)/(z/2) < 5/4 at hb
  rw [lt_div_iff₀ hz] at ha
  rw [div_lt_iff₀ (by positivity)] at hb
  linarith

end JT
