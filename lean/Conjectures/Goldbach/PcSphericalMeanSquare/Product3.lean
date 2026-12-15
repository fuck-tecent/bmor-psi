import Conjectures.Goldbach.PcSphericalMeanSquare.Product2

namespace SphMS
open Finset Real CarryGap PCDist
noncomputable section
namespace SpherePC

theorem sq_sum_grid {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → Finset ℕ) (f : (ι → ℕ) → ℝ) :
    (∑ z ∈ grid (fun i => t i ×ˢ t i), f (fun i => (z i).1) * f (fun i => (z i).2)) =
    (∑ x ∈ grid t, f x)^2 := by
  rw [pair_sum t t (fun x y => f x * f y),sq,sum_mul_sum]

end SpherePC
end
end SphMS

namespace SphMS
open Finset Real CarryGap
noncomputable section
namespace SpherePC

def speed (b k : ℕ) (κ : ℝ) := min (rate b / (k:ℝ)^2) (κ/2)

theorem speed_pos (b : ℕ) {k : ℕ} {κ : ℝ} (hk : 0 < k) (hc : 0 < κ) :
    0 < speed b k κ := lt_min (div_pos (rate_pos _) (by positivity)) (by positivity)

theorem high_decay {h b k : ℕ} {p κ : ℝ} (hk : 0 < k) (hh : 2*k^2 ≤ h) (hp : 0 < p) :
    exp (-2 * rate b * p) ^ (h/k^2) ≤ exp (-speed b k κ * (p*h)) := by
  let d := h/k^2
  have hk2 : 0 < k^2 := by positivity
  have h1 : 1 ≤ d := (Nat.le_div_iff_mul_le hk2).mpr (by omega)
  have h2 := Nat.mod_add_div h (k^2)
  have h3 := Nat.mod_lt h hk2
  have hn := Nat.mul_le_mul_left (k^2) h1
  change k^2 * 1 ≤ k^2 * (h/k^2) at hn
  have hu : (h:ℝ) ≤ 2 * (k:ℝ)^2 * d := by
    exact_mod_cast (show h ≤ 2 * k^2 * d by rw [mul_assoc]; unfold d; omega)
  rw [← exp_nat_mul,exp_le_exp]
  have he : speed b k κ * h ≤ rate b * (2*(d:ℝ)) :=
    calc
      _ ≤ (rate b / (k:ℝ)^2) * (2*(k:ℝ)^2*d) := by
        exact mul_le_mul (min_le_left _ _) hu (by positivity)
          (div_nonneg (rate_pos _).le (by positivity))
      _ = _ := by field_simp
  unfold d at he
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

theorem low_decay {h b k n : ℕ} {p κ : ℝ} (hk : 0 < k) (hκ : 0 < κ)
    (he : 4 ≤ κ*k) (hn : n ≤ h) (hp : p ≤ 1) :
    (1+(k:ℝ)⁻¹)^n * ((k:ℝ)⁻¹)⁻¹^(h/k^2) * exp (-κ*h) ≤
      exp (-speed b k κ * (p*h)) := by
  have hk' : 0 < (k:ℝ) := by positivity
  rw [inv_inv]
  have h1 : (1+(k:ℝ)⁻¹)^n ≤ exp (h * (k:ℝ)⁻¹) := by
    rw [exp_nat_mul]
    apply le_trans (pow_le_pow_right₀ (show (1:ℝ) ≤ 1+(k:ℝ)⁻¹ by
      exact le_add_of_nonneg_right (by positivity)) hn)
    apply pow_le_pow_left₀ (by positivity)
    rw [add_comm]
    exact add_one_le_exp _
  have h2 : (k:ℝ)^(h/k^2) ≤ exp (h * (k:ℝ)⁻¹) := by
    refine (pow_le_pow_left₀ hk'.le (show (k:ℝ) ≤ exp k by linarith [add_one_le_exp (k:ℝ)])
      (h/k^2)).trans ?_
    rw [← exp_nat_mul,exp_le_exp,← div_eq_mul_inv,le_div_iff₀ hk',mul_assoc,← sq]
    exact_mod_cast Nat.div_mul_le_self h (k^2)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
    (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  have h4 : 4 * (k:ℝ)⁻¹ ≤ κ := (mul_inv_le_iff₀ hk').mpr he
  have h5 : speed b k κ * p ≤ κ/2 :=
    (mul_le_of_le_one_right (speed_pos b hk hκ).le hp).trans (min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α:=ℝ) h),
    mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α:=ℝ) h)]

end SpherePC
end
end SphMS

namespace SphMS
open Finset
noncomputable section
namespace SpherePC

def bin (n : ℕ) (p : ℝ) (k : ℕ) := p^k * (1-p)^(n-k) * n.choose k

variable {n s k : ℕ} {p : ℝ}

theorem bin_nn (n : ℕ) (hp : 0 < p) (hq : p < 1) (k : ℕ) : 0 ≤ bin n p k := by
  unfold bin; have := sub_pos.mpr hq; positivity

theorem bin_step (p : ℝ) (hk : k < n) :
    bin n p (k+1) * ((k+1:ℝ)*(1-p)) = bin n p k * ((n-(k:ℝ))*p) := by
  have hc : (n.choose (k+1):ℝ) * ((k:ℝ)+1) = n.choose k * ((n:ℝ)-k) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq n k
  unfold bin
  rw [pow_succ,show n-k = n-(k+1)+1 by omega,pow_succ (1-p)]
  linear_combination p^k*p*(1-p)^(n-(k+1))*(1-p) * hc

theorem bin_low (hp : 0 < p) (hq : p < 1) (he : (n:ℝ)*p = s)
    (hs : s ≤ n) (hk : k ≤ s) : bin n p k ≤ bin n p s := by
  have ha : MonotoneOn (bin n p) (Set.Iic s) := by
    intro i hi j hj hij
    change j ≤ s at hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      refine (ih (by omega)).trans ?_
      have h1 : (j:ℝ)+1 ≤ s := by exact_mod_cast hj
      have h2 : ((j:ℝ)+1)*(1-p) ≤ (n-(j:ℝ))*p := by linarith
      apply le_of_mul_le_mul_right _ (mul_pos (by positivity : 0 < (j:ℝ)+1) (sub_pos.mpr hq))
      rw [bin_step p (by omega : j < n)]
      exact mul_le_mul_of_nonneg_left h2 (bin_nn n hp hq _)
  exact ha hk (le_refl s) hk

theorem bin_high (hp : 0 < p) (hq : p < 1) (he : (n:ℝ)*p = s)
    (hs : s ≤ k) (hk : k < n) :
    ((s:ℝ)+1)*bin n p (k+1) ≤ s*bin n p k := by
  have h1 : (s:ℝ) ≤ k := by exact_mod_cast hs
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hq)
  calc
    _ ≤ bin n p (k+1) * ((k+1:ℝ)*(1-p)) := by
      rw [mul_comm (_+1) _,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (bin_nn n hp hq _)
    _ = _ := bin_step p hk
    _ ≤ _ := by
      rw [mul_comm (s:ℝ) _,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (bin_nn n hp hq _)

theorem mode (hp : 0 < p) (hq : p < 1) (he : (n:ℝ)*p = s)
    (hs : s ≤ n) : 1 ≤ (2*(s:ℝ)+1)*bin n p s := by
  have hb (k) (hk : s ≤ k) (hn : k ≤ n) :
      (∑ i ∈ range (k+1), bin n p i) + s * bin n p k ≤ (2*(s:ℝ)+1)*bin n p s := by
    induction k, hk using Nat.le_induction with
    | base =>
      have h1 : (∑ i ∈ range (s+1), bin n p i) ≤ ∑ _i ∈ range (s+1), bin n p s :=
        sum_le_sum fun i hi => bin_low hp hq he hs (Nat.le_of_lt_succ (mem_range.mp hi))
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] at h1
      linarith only [h1]
    | succ k hk ih =>
      rw [sum_range_succ]
      linarith only [ih (by omega),bin_high hp hq he hk (by omega)]
  have htotal : (∑ i ∈ range (n+1), bin n p i) = 1 := by
    rw [show (∑ i ∈ range (n+1), bin n p i) = (p+(1-p))^n from
      (add_pow p (1-p) n).symm,show p+(1-p)=1 by ring,one_pow]
  have hu := hb n hs le_rfl
  rw [htotal] at hu
  exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (bin_nn n hp hq n))).trans hu

end SpherePC
end
end SphMS

namespace SphMS
open Finset CarryGap
noncomputable section
namespace SpherePC

variable {h : ℕ}

def flips (J : Finset (Fin h)) (o r : Fin h → ℕ) := J.filter fun i => r i ≠ o i

def shell (K : ℕ) (J : Finset (Fin h)) (o : Fin h → ℕ) (t : ℕ) :=
  (grid (fun _ : Fin h => range (K+1))).filter fun r =>
    (∀ i ∉ J, r i = o i) ∧ (flips J o r).card = t

theorem shell_le {K J o t} {r : Fin h → ℕ} (hr : r ∈ shell K J o t) (i) : r i ≤ K :=
  Nat.le_of_lt_succ (mem_range.mp (mem.mp (mem_filter.mp hr).1 i))

namespace Cfg
variable (a : Cfg h)

theorem shell_fiber {s} {U} (hu : U ∈ a.J.powersetCard s) :
    (shell a.K a.J a.o s).filter (fun r => flips a.J a.o r = U) =
      grid (fun i => if i ∈ U then (range (a.K+1)).erase (a.o i) else {a.o i}) := by
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hu
  ext r
  rw [mem_filter,mem]
  constructor
  · rintro ⟨hr,hf⟩ i
    split
    · next hi =>
      rw [← hf] at hi
      exact mem_erase.mpr ⟨(mem_filter.mp hi).2,mem.mp (mem_filter.mp hr).1 i⟩
    · next hi =>
      refine mem_singleton.mpr ?_
      by_cases h : i ∈ a.J
      · exact by_contra fun hn => hi (hf ▸ (show i ∈ flips a.J a.o r from mem_filter.mpr ⟨h,hn⟩))
      · exact (mem_filter.mp hr).2.1 i h
  · intro h
    have h1 (i) (hi : i ∈ U) : r i ≠ a.o i ∧ r i ∈ range (a.K+1) := by
      simpa [hi] using h i
    have h2 (i) (hi : i ∉ U) : r i = a.o i := by simpa [hi] using h i
    have hf : flips a.J a.o r = U := by
      ext i
      rw [flips,mem_filter]
      exact ⟨fun hx => by_contra fun hn => hx.2 (h2 i hn),fun hi => ⟨hs hi,(h1 i hi).1⟩⟩
    refine ⟨mem_filter.mpr ⟨mem.mpr ?_,fun i hi => h2 i (fun h => hi (hs h)),hf ▸ he⟩,hf⟩
    intro i
    by_cases hi : i ∈ U
    · exact (h1 i hi).2
    · rw [h2 i hi]; exact mem_range.mpr (Nat.lt_succ_of_le (a.bound i))

theorem shell_card (s) :
    (shell a.K a.J a.o s).card = a.J.card.choose s * a.K^s := by
  have hf : ∀ r ∈ shell a.K a.J a.o s, flips a.J a.o r ∈ a.J.powersetCard s :=
    fun _ hr => mem_powersetCard.mpr ⟨filter_subset ..,(mem_filter.mp hr).2.2⟩
  rw [card_eq_sum_card_fiberwise hf]
  calc
    _ = ∑ _U ∈ a.J.powersetCard s, a.K^s := by
      refine sum_congr rfl ?_
      intro U hu
      rw [a.shell_fiber hu,grid,Fintype.card_piFinset]
      have he (i) : (if i ∈ U then (range (a.K+1)).erase (a.o i) else {a.o i}).card =
          if i ∈ U then a.K else 1 := by
        split
        · rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le (a.bound i))),card_range]
          omega
        · exact card_singleton _
      simp_rw [he]
      rw [prod_ite_mem_eq,prod_const,(mem_powersetCard.mp hu).2]
    _ = _ := by rw [sum_const,smul_eq_mul,card_powersetCard]

def atom (s : ℕ) := (a.p/a.K)^s * (1-a.p)^(a.J.card-s)

theorem weight_shell {s r} (hr : r ∈ shell a.K a.J a.o s) :
    wt a.mdl.prob r = a.atom s := by
  have hf := (mem_filter.mp hr).2.1
  have hs := (mem_filter.mp hr).2.2
  have he (i) : a.mdl.prob i (r i) =
      if i ∈ a.J then (if r i ≠ a.o i then a.p/a.K else 1-a.p) else 1 := by
    by_cases hi : i ∈ a.J
    · by_cases e : r i = a.o i <;> simp [Model.prob,mdl,hi,Params.prob,e]
    · simp [Model.prob,mdl,hi,hf i hi]
  have hc := card_filter_add_card_filter_not (s := a.J) (fun i => r i ≠ a.o i)
  unfold flips at hs
  unfold wt
  simp_rw [he]
  rw [prod_ite_mem_eq,prod_ite,prod_const,prod_const,hs,atom,
    show (a.J.filter (fun i => ¬r i ≠ a.o i)).card = a.J.card-s by omega]

theorem mass_shell (s) :
    (shell a.K a.J a.o s).card * a.atom s = bin a.J.card a.p s := by
  have hk : (a.K:ℝ) ≠ 0 := (Nat.cast_pos.mpr a.hk).ne'
  rw [a.shell_card,Nat.cast_mul,Nat.cast_pow,atom,bin,div_pow]
  field_simp

theorem condition {s} (hs : s ≤ a.J.card) (he : (a.J.card:ℝ)*a.p = s)
    (f : (Fin h → ℕ) → ℝ) (hn : ∀ r ∈ grid a.mdl.plans, 0 ≤ f r) :
    mean (shell a.K a.J a.o s) f ≤ (2*(s:ℝ)+1)*av a.mdl.plans a.mdl.prob f := by
  let S := shell a.K a.J a.o s
  have sub : S ⊆ grid a.mdl.plans := filter_subset ..
  have hc : 0 < (S.card:ℝ) := by
    rw [Nat.cast_pos,shell_card]
    exact Nat.mul_pos (Nat.choose_pos hs) (pow_pos a.hk _)
  have hp := mode a.hp (by linarith [a.hq]) he hs
  rw [← a.mass_shell] at hp
  have hle : a.atom s * ∑ r ∈ S, f r ≤ av a.mdl.plans a.mdl.prob f := by
    rw [mul_sum]
    exact (sum_congr rfl (fun r hr => congrArg (· * f r) (a.weight_shell hr).symm)).le.trans
      (sum_le_sum_of_subset_of_nonneg sub fun r hr _ =>
        mul_nonneg (a.mdl.probW_nn r hr) (hn r hr))
  calc
    _ = (S.card:ℝ)⁻¹ * ∑ r ∈ S, f r := rfl
    _ ≤ ((2*(s:ℝ)+1)*a.atom s) * ∑ r ∈ S, f r := by
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun r hr => hn r (sub hr))
      rw [inv_le_iff_one_le_mul₀ hc]
      exact hp.trans_eq (by unfold S; ring)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle (by positivity)

end Cfg
end SpherePC
end
end SphMS
