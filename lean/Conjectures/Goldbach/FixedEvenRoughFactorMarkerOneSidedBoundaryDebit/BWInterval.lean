import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BWRows
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Boundary
open Debit
variable {x p d l r : ℕ}
def η := ν/2
lemma η_pos : 0 < η := by norm_num [η,ν]

def residue (x n : ℕ) := raw x n - adapt x
def cost (x d : ℕ) := 5*((x:ℝ)/d) / (log x)^3

structure Good (x : ℕ) : Prop where
  hx : 2 ≤ x
  hl : 1 ≤ log x
  hs : y x < (x:ℝ)^η
  hη : 2 ≤ (x:ℝ)^η
  hw : weight x ≤ log x
  he : ∀ d l r : ℕ, (∀ p ∈ Y x, ¬ p ∣ d) →
      (x:ℝ)^η < l → l ≤ r → d*r ≤ x →
      |(∑ q ∈ primes l r, raw x (d*q)) - M l r * adapt x| ≤ 3 * r / (log x)^4 ∧
      |((primes l r).card:ℝ) - M l r| ≤ 2 * r / (log x)^4

lemma good : ∀ᶠ x : ℕ in atTop, Good x := by
  filter_upwards [eventually_ge_atTop 2,log_inf.eventually_ge_atTop 1,cut_level η_pos,
    ((tendsto_rpow_atTop η_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
    costs,estimate η_pos] with x hx hl hs hη hw he
  exact ⟨hx,hl,hs.1,hη,hw.1,he⟩

lemma adapt_le (hx : Good x) : |adapt x| ≤ log x := by
  have hs : ∀ p ∈ active x, Nat.Prime p := fun p hp => (mem_active.mp hp).1.2
  have ht : 0 ≤ survive g (active x) :=
    prod_nonneg fun p hp => sub_nonneg.mpr (g_ok (hs p hp)).2
  have hv : survive g (active x) ≤ 1 :=
    prod_le_one₀ (fun p hp => sub_nonneg.mpr (g_ok (hs p hp)).2)
      (fun p hp => sub_le_self _ (g_ok (hs p hp)).1)
  rw [adapt,abs_of_nonneg (mul_nonneg ht (weight_pos x).le)]
  exact (mul_le_of_le_one_left (weight_pos x).le hv).trans hx.hw

lemma bound_residue (hx : Good x) (hd : 0 < d) (hc : ∀ p ∈ Y x, ¬p ∣ d)
    (hl : (x:ℝ)^η < l) (hlr : l ≤ r) (hr : d*r ≤ x) :
    |∑ q ∈ primes l r, residue x (d*q)| ≤ cost x d := by
  have hh := hx.he d l r hc hl hlr hr
  have hL := hx.hl
  have h₁ := mul_le_mul hh.2 (adapt_le hx) (abs_nonneg _) (by positivity)
  simp only [residue,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [← abs_mul,sub_mul] at h₁
  apply le_trans (abs_sub_le _ (M l r * adapt x) _)
  rw [abs_sub_comm (M l r * adapt x)]
  apply (add_le_add hh.1 h₁).trans
  have hu : (r:ℝ) ≤ (x:ℝ)/d :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast (Nat.mul_comm r d).le.trans hr)
  unfold cost
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 5))
    (by positivity))
  field_simp
  nlinarith

lemma t_large (hx : Good x) (hp : p.Prime) (ht : ν ≤ t x p) :
    (x:ℝ)^η + 1 < p := by
  have hx' := hx.hx
  have he : ((x:ℝ)^η)^2 ≤ p := by
    rw [← Real.rpow_mul_natCast (by positivity),show η * (↑(2:ℕ):ℝ) = ν by unfold η;norm_num]
    have hlog := Real.log_pos (by exact_mod_cast hx' : (1:ℝ)<x)
    apply (Real.log_le_log_iff (by positivity) (by exact_mod_cast hp.pos)).mp
    rw [Real.log_rpow (by positivity)]
    exact (le_div_iff₀ hlog).mp ht
  nlinarith [hx.hη]

def Interval (V : Finset ℕ) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ p : ℕ, p.Prime → a ≤ p → p ≤ b → p ∈ V

lemma interval_residue (hx : Good x) (hd : 0 < d) {V : Finset ℕ}
    (hV : V ⊆ row x d) (hI : Interval V) :
    |∑ q ∈ V, residue x (d*q)| ≤ cost x d := by
  rcases V.eq_empty_or_nonempty with rfl|hne
  · have hl := hx.hl
    simp only [sum_empty,abs_zero,cost]
    positivity
  let a := V.min' hne
  let b := V.max' hne
  have ha : a ∈ V := min'_mem _ _
  have hb : b ∈ V := max'_mem _ _
  obtain ⟨hp,_,_,ht,hm⟩ := entry hd (hV ha)
  have hc : ∀ p ∈ Y x, ¬ p ∣ d := by
    intro p hpp hpd
    have hy := mem_Y.mp hpp
    have hv := t_large hx hy.2 (hm p (Nat.mem_primeFactors.mpr ⟨hy.2,hpd,hd.ne'⟩)).1
    linarith [hx.hs,hy.1]
  have hv : (x:ℝ)^η < (↑(a-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hp.one_le,Nat.cast_one]
    linarith [t_large hx hp ht]
  have he : V = primes (a-1) b := by
    ext p
    rw [primes,mem_filter,mem_Ioc]
    have := hp.pos
    have hiff : a-1<p ↔ a≤p := by omega
    rw [hiff]
    exact ⟨fun h => ⟨⟨min'_le _ _ h,le_max' _ _ h⟩,(entry hd (hV h)).1⟩,
      fun h => hI a ha b hb p h.2 h.1.1 h.1.2⟩
  rw [he]
  exact bound_residue hx hd hc hv ((Nat.sub_le a 1).trans (min'_le _ b hb))
    (entry hd (hV hb)).2.2.1

end Boundary
end
