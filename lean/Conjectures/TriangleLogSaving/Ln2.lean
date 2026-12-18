import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.Goldbach.Gallagher1975PrimesPlusPowersOfTwoDensityOne.FourierBound
import Conjectures.Goldbach.Gallagher1975PrimesPlusPowersOfTwoDensityOne.ModelMoment

/- The one-step test starts with the cyclic one-shift energy bound.
A test of small total boundary is stable when a fixed number of further
shifts are appended. We shorten the range of exponents by a vanishing
fraction to account for wrap-around. On the shorter range, the Fourier
and model moment estimates give quadratic proximity to the constant
two on odd numbers. The same estimate for the whole interval normalizes
the prime count, so no separate progression asymptotic is needed. -/

section
noncomputable section
namespace LN2
open Finset Filter Topology
open scoped Classical

def n (H x : ℕ) := 2*H+2*x+1

def P (H : ℕ) := (range H).filter fun x => (n H x).Prime

def v (V : Finset ℕ) (x : ℕ) : ℝ := if x ∈ V then 1 else 0

def b (H M : ℕ) (V : Finset ℕ) : ℝ :=
  (∑ i ∈ range M, (((range H).filter fun x =>
    decide (x ∈ V) != decide ((x+2^i) % H ∈ V)).card:ℝ))/H

def sx {K l : ℕ} (t : Fin K → Fin l) := ∑ i, (2:ℕ) ^ (t i).val

def avg (H l K : ℕ) (V : Finset ℕ) : ℝ :=
  (∑ t : Fin K → Fin l, ∑ x ∈ P H, v V ((x + sx t) % H)) / (l:ℝ)^K

def E (H l y : ℕ) : ℝ :=
  ∑ i : Fin l, ∑ x ∈ P H, if (x+2^i.val) % H = y then (1:ℝ) else 0

def vm (H l K y : ℕ) : ℝ :=
  (∑ t : Fin K → Fin l, ArithmeticFunction.vonMangoldt (n H y - 2 * sx t)) / (l:ℝ)^K

def ell (H : ℕ) : ℕ :=
  ⌊Real.log (((4*H:ℕ):ℝ) / (16 * Real.log (4*H:ℕ) ^ 2)) / Real.log 2⌋₊

end LN2
end
end

section
noncomputable section
namespace LN2
open Finset Filter
open Goldbach.ShortComb Goldbach.ShortShift

namespace Lift

def J (M z : ℕ) : ℝ :=
  (((Icc 1 M).filter (fun e => Nat.Prime (z-2^e))).card : ℝ)

theorem Jsum (M z : ℕ) : J M z =
    ∑ e ∈ Icc 1 M, if Nat.Prime (z-2^e) then (1:ℝ) else 0 := by
  simp [J]

theorem one_col (H i y : ℕ) (hi : 2^i ≤ H) :
    (∑ x ∈ P H, if (x+2^i) % H=y then (1:ℝ) else 0) ≤
      (if Nat.Prime (n H y-2^(i+1)) then (1:ℝ) else 0) +
      (if Nat.Prime (n H (y+H)-2^(i+1)) then (1:ℝ) else 0) := by
  let T := (P H).filter (fun x => (x+2^i) % H=y)
  have eqv (x : ℕ) (hx : x ∈ T) : x+2^i=y ∨ x+2^i=y+H := by
    obtain ⟨hpx, he⟩ := mem_filter.mp hx
    have hx' := mem_range.mp (mem_filter.mp hpx).1
    by_cases h : x+2^i < H
    · exact Or.inl ((Nat.mod_eq_of_lt h).symm.trans he)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at he
      exact Or.inr (by omega)
  have hT : T.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x z hx hz
    have a := eqv x hx
    have b := eqv z hz
    have c := mem_range.mp (mem_filter.mp (mem_filter.mp hx).1).1
    have d := mem_range.mp (mem_filter.mp (mem_filter.mp hz).1).1
    omega
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change (T.card:ℝ) ≤ _
  rcases T.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,card_empty, Nat.cast_zero]; split_ifs <;> norm_num
  have hp : Nat.Prime (n H x) := (mem_filter.mp (mem_filter.mp hx).1).2
  have hn : (T.card:ℝ) ≤ 1 := by exact_mod_cast hT
  rcases eqv x hx with h|h
  · have a : n H y - 2^(i+1) = n H x := by unfold n; rw [pow_succ]; omega
    rw [a,ite_eq_left hp]
    exact hn.trans (le_add_of_nonneg_right (by split <;> norm_num))
  · have a : n H (y+H) - 2^(i+1) = n H x := by unfold n; rw [pow_succ]; omega
    rw [a,ite_eq_left hp]
    exact hn.trans (le_add_of_nonneg_left (by split <;> norm_num))

theorem lift (M l y : ℕ) (hl : l ≤ M) :
    E (2^M) l y ≤ J M (n (2^M) y) + J M (n (2^M) (y + 2^M)) := by
  rw [Jsum,Jsum,← sum_add_distrib]
  unfold E
  apply sum_le_sum_of_injOn (fun i : Fin l => i.val+1)
  · intro a _ b _ hab
    exact Fin.ext (Nat.succ.inj hab)
  · intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _
    exact one_col _ _ _ (Nat.pow_le_pow_right (by decide) (by omega : i.val ≤ M))
  · intro a _ _; split_ifs <;> norm_num

theorem unroll (M l H : ℕ) (hH : H = 2^M) (hl : l ≤ M) :
    (∑ y ∈ range H, (E H l y)^2) ≤
      2 * ∑ z ∈ Ico (2*H) (2*H+4*H), J M z ^ 2 := by
  calc
    _ ≤ 2 * ∑ y ∈ range H, (J M (n H y)^2 + J M (n H (y+H))^2) := by
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      have hn : 0 ≤ E H l y := by unfold E; positivity
      have b := pow_le_pow_left₀ hn (show E H l y ≤ _ from hH.symm ▸ lift M l y hl) 2
      nlinarith only [b,sq_nonneg (J M (n H y) - J M (n H (y+H)))]
    _ = 2 * ∑ y ∈ range (H+H), J M (n H y)^2 := by
      rw [sum_add_distrib, sum_range_add]
      simp_rw [Nat.add_comm H]
    _ ≤ _ := by
      gcongr
      apply sum_le_sum_of_injOn (n H)
      · intro a _ b _ hh; unfold n at hh; omega
      · intro z hz
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        have := mem_range.mp hy
        unfold n
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      · intro _ _; exact le_rfl
      · intro _ _ _; exact sq_nonneg _

theorem aggregate :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ W ≥ N, ∀ X M : ℕ, 2^M ≤ X →
      (∑ u ∈ increasing (Icc 1 M), (hit X W u.1 u.2 : ℝ)) * Real.log W ^ 2 ≤
        B * W * (M:ℝ)^2 := by
  obtain ⟨N,hN⟩ := pairs
  obtain ⟨C,hC,hm⟩ := Goldbach.BinarySieve.mean
  refine ⟨4114*C,by positivity,N,?_⟩
  intro W hW X M hX
  have hn (k : ℕ) : 0 ≤ A k := by
    unfold A
    refine prod_nonneg fun p hp => ?_
    have hp' : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact add_nonneg zero_le_one (div_nonneg zero_le_one (sub_nonneg.mpr hp'.le))
  have hs : (∑ u ∈ increasing (Icc 1 M), A (u.2-u.1)) ≤ M * (C * M : ℝ) :=
    (gap_mass M A hn).trans (mul_le_mul_of_nonneg_left (hm M) (Nat.cast_nonneg M))
  rw [sum_mul]
  calc
    _ ≤ ∑ u ∈ increasing (Icc 1 M), (4114 * (W:ℝ)) * A (u.2-u.1) := by
      refine sum_le_sum fun u hu => ?_
      obtain ⟨hu,hlt⟩ := mem_filter.mp hu
      obtain ⟨h₁,h₂⟩ := mem_product.mp hu
      have he := (mem_Icc.mp h₁).1
      have hf := (mem_Icc.mp h₂).2
      have hxx := (Nat.pow_le_pow_right (show 0 < 2 by decide) hf).trans hX
      rw [← gap u.1 u.2 he hlt]
      refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hit_le X W _ _ hlt hxx))
        (sq_nonneg _)) (hN W hW _ _ ?_ ?_)
      · exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) hlt)
      · exact Nat.dvd_sub (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega))
    _ ≤ (4114 * (W:ℝ)) * (M * (C * M : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem ordinary :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ W ≥ N, ∀ X M : ℕ, 2^M ≤ X → 2^M ≤ W →
      (∑ z ∈ Ico X (X+W), J M z ^ 2) ≤ C * W := by
  obtain ⟨B,hB,N,hN⟩ := aggregate
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1+4*(B / Real.log 2 ^ 2),by positivity,max N 2,?_⟩
  intro W hW X M hX hMW
  have hW' : 1 < (W:ℝ) := by exact_mod_cast (le_max_right N 2).trans hW
  have hw := Real.log_pos hW'
  have hn : (M:ℝ) * Real.log 2 ≤ Real.log W := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hMW
  have hpair := hN W ((le_max_left N 2).trans hW) X M hX
  have hsum : (∑ u ∈ increasing (Icc 1 M), (hit X W u.1 u.2 : ℝ))
      ≤ B / Real.log 2 ^ 2 * W := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hw)
    refine hpair.trans ?_
    calc
      _ = B / Real.log 2 ^ 2 * W * ((M:ℝ) * Real.log 2)^2 := by
        field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hn _
  have hc : (∑ z ∈ Ico X (X+W), J M z ^ 2) ≤ (W:ℝ) +
      4 * ∑ u ∈ increasing (Icc 1 M), (hit X W u.1 u.2 : ℝ) := by
    have he := energy (Ico X (X+W)) (Icc 1 M) (fun z e => Nat.Prime (z - 2^e))
    rw [Nat.card_Ico,Nat.add_sub_cancel_left] at he
    unfold J hit
    exact_mod_cast he
  exact hc.trans (by linarith only [hsum])

end Lift

theorem one_energy : ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℕ in atTop, ∀ l : ℕ, l ≤ M →
    (∑ y ∈ range (2^M), (E (2^M) l y)^2) ≤ C * (2:ℝ)^M := by
  obtain ⟨C,hC,N,hN⟩ := Lift.ordinary
  refine ⟨8*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with M hM l hl
  have hm : M < 2^M := Nat.lt_two_pow_self
  have he := hN (4 * 2^M) (by omega) (2 * 2^M) M (by omega) (by omega)
  apply (Lift.unroll M l (2^M) rfl hl).trans
  push_cast at he
  linarith only [he]

end LN2
end
end

section
noncomputable section
namespace LN2
open Finset Filter Topology
open scoped Classical


def D (M : ℕ) := (range M).image (fun i => (2:ℕ)^i)

def hit (H M : ℕ) (V : Finset ℕ) :=
  (((P H) ×ˢ D M).filter fun p => (p.1+p.2) % H ∈ V).card

def row (H i : ℕ) (V : Finset ℕ) : ℝ :=
  ∑ x ∈ P H, v V ((x + 2^i) % H)

theorem avg_one (H M : ℕ) (V : Finset ℕ) :
    avg H M 1 V = (∑ i ∈ range M, row H i V) / M := by
  unfold avg
  rw [pow_one, ← Fin.sum_univ_eq_sum_range (fun i => row H i V)]
  congr 1
  let eqv : (Fin 1 → Fin M) ≃ Fin M :=
    ⟨fun t => t 0, fun i _ => i, fun f => funext fun _ => congrArg f (Subsingleton.elim _ _),
      fun _ => rfl⟩
  apply Fintype.sum_equiv eqv
  intro t
  have h : sx t = 2^(t 0).val := by simp [sx]
  rw [h]
  rfl

theorem avg_hit (H M : ℕ) (V : Finset ℕ) :
    avg H M 1 V = (hit H M V : ℝ) / M := by
  rw [avg_one, hit, ← sum_boole, sum_product, sum_comm]
  unfold D
  rw [sum_image]
  · rfl
  · intro i _ j _ hij
    exact (pow_right_strictMono₀ (by norm_num : 1 < (2:ℕ))).injective hij

theorem avg_univ (H l K : ℕ) (hH : 0 < H) (hl : 0 < l) :
    avg H l K (range H) = (P H).card := by
  unfold avg v
  simp only [mem_range, Nat.mod_lt _ hH, ite_true, sum_const, nsmul_eq_mul, mul_one,
    card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  field_simp

private theorem row_bounds (H i : ℕ) (V : Finset ℕ) :
    0 ≤ row H i V ∧ row H i V ≤ (P H).card := by
  unfold row v
  constructor
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  · simpa using sum_le_sum (s := P H) (f := fun x => if (x + 2^i) % H ∈ V then (1:ℝ) else 0)
      (g := fun _ => (1:ℝ)) (fun _ _ => by split <;> norm_num)

theorem trim_one (H M l : ℕ) (hl : 0 < l) (hlM : l ≤ M)
    (δ : ℝ) (hd : (M:ℝ)-l ≤ δ*M) (V : Finset ℕ) :
    |avg H M 1 V - avg H l 1 V| ≤ δ * (P H).card := by
  let s (a r : ℕ) := ∑ i ∈ range r, row H (a+i) V
  have hb (a r : ℕ) : 0 ≤ s a r ∧ s a r ≤ r*(P H).card := by
    constructor
    · exact sum_nonneg fun _ _ => (row_bounds _ _ _).1
    · simpa only [sum_const, nsmul_eq_mul, card_range] using
        sum_le_sum (s := range r) (fun i _ => (row_bounds H (a+i) V).2)
  have hm : 0 < M := hl.trans_le hlM
  have hs : avg H l 1 V = s 0 l / l := by simp [avg_one,s]
  have hs' : avg H M 1 V = (s 0 l + s l (M-l)) / M := by
    rw [avg_one]
    have hh := sum_range_add (fun i => row H i V) l (M-l)
    rw [Nat.add_sub_of_le hlM] at hh
    simp only [s,zero_add]
    rw [hh]
  have h₁ : 0 ≤ s 0 l / (l:ℝ) := div_nonneg (hb _ _).1 (Nat.cast_nonneg _)
  have h₂ : s 0 l / (l:ℝ) ≤ (P H).card := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (hb _ _).2
  have h₃ := (hb l (M-l)).2
  rw [Nat.cast_sub hlM] at h₃
  have h₄ : 0 ≤ (M:ℝ)-l := sub_nonneg.mpr (by exact_mod_cast hlM)
  have h₅ := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) (P H).card)
  rw [hs,hs', div_sub' (by positivity : (M:ℝ) ≠ 0)]
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < M),div_le_iff₀ (by positivity)]
  have hx : (l:ℝ) * (s 0 l / (l:ℝ)) = s 0 l := by field_simp
  apply abs_le.mpr
  constructor
  · nlinarith only [hx, h₅, mul_le_mul_of_nonneg_left h₂ h₄, (hb l (M-l)).1]
  · nlinarith only [hx, h₅, h₃, mul_nonneg h₄ h₁]

end LN2
end
end

section
noncomputable section
namespace LN2
open Finset Filter Topology

namespace PTf

def mang (k : ℕ) : ℝ := ArithmeticFunction.vonMangoldt k
def thetaTerm (k : ℕ) : ℝ := if k.Prime then Real.log k else 0
def L (H : ℕ) : ℝ := Real.log (4*H:ℝ)
def cutoff (H x : ℕ) : ℝ := if (n H x).Prime then L H else 0

lemma n_low (H x : ℕ) : 2*H < n H x := by unfold n; omega
lemma n_high {H x : ℕ} (hx : x ∈ range H) : n H x ≤ 4*H := by
  have := mem_range.mp hx
  unfold n
  omega

lemma L_pos {H : ℕ} (h : 0 < H) : 0 < L H := by
  apply Real.log_pos
  exact_mod_cast (by omega : 1 < 4*H)

lemma mang_pos (k : ℕ) : 0 ≤ mang k := ArithmeticFunction.vonMangoldt_nonneg

lemma mang_le {H k : ℕ} (h : 0 < H) (hk : k ≤ 4*H) : mang k ≤ L H := by
  by_cases hz : k = 0
  · simpa [hz,mang] using (L_pos h).le
  · exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by positivity) (by exact_mod_cast hk))

lemma theta_le_mang (k : ℕ) : thetaTerm k ≤ mang k := by
  by_cases h : k.Prime
  · simp only [thetaTerm, ite_eq_left h, mang, ArithmeticFunction.vonMangoldt_apply_prime h, le_refl]
  · simpa only [thetaTerm, ite_eq_right h] using mang_pos k

lemma v_bounds (V : Finset ℕ) (x : ℕ) : 0 ≤ v V x ∧ v V x ≤ 1 := by
  unfold v
  split <;> norm_num

lemma n_inj (H : ℕ) : Function.Injective (n H) := by
  intro x y h
  unfold n at h
  omega

lemma prime_count (H : ℕ) : (P H).card ≤ (4*H).primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine card_le_card_of_injOn (n H) ?_ (n_inj H).injOn
  intro x hx
  obtain ⟨hx, hp⟩ := mem_filter.mp hx
  exact Nat.mem_primesLE.mpr ⟨n_high hx, hp⟩

lemma power_total (H : ℕ) (hH : 0 < H) :
    (∑ x ∈ range H, (mang (n H x) - thetaTerm (n H x))) ≤
      2 * Real.sqrt (4*H) * L H := by
  have hs : (range H).image (n H) ⊆ Ioc 0 (4*H) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (n_low H x),n_high hx⟩
  have hsub := sum_le_sum_of_subset_of_nonneg (f := fun a => mang a - thetaTerm a) hs
    (fun a _ _ => sub_nonneg.mpr (theta_le_mang a))
  rw [sum_image (n_inj H).injOn] at hsub
  apply hsub.trans
  have he : (∑ a ∈ Ioc 0 (4*H), (mang a - thetaTerm a)) =
      Chebyshev.psi (4*H:ℕ) - Chebyshev.theta (4*H:ℕ) := by
    simp only [sum_sub_distrib, mang, thetaTerm, Chebyshev.psi, Chebyshev.theta,
       Nat.floor_natCast, sum_filter]
  rw [he]
  have h := Chebyshev.psi_sub_theta_le (x := (4*H:ℕ)) (by exact_mod_cast (by omega : 1 ≤ 4*H))
  simpa only [L, Nat.cast_mul, Nat.cast_ofNat] using h

lemma log_diff {H x : ℕ} (hx : x ∈ range H) :
    |L H - Real.log (n H x)| ≤ Real.log 2 := by
  have hp : (0:ℝ) < n H x := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (n_low H x))
  have hH : 0 < H := Nat.zero_lt_of_lt (mem_range.mp hx)
  have hq : (0:ℝ) < 4 * H := by positivity
  have hs : (4:ℝ)*H ≤ 2 * n H x := by
    exact_mod_cast (by have := n_low H x; omega : 4*H ≤ 2*n H x)
  have hl : Real.log (n H x) ≤ L H := Real.log_le_log hp (by exact_mod_cast n_high hx)
  rw [abs_of_nonneg (sub_nonneg.mpr hl), sub_le_iff_le_add]
  rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne']
  exact Real.log_le_log hq hs

lemma one_bound {H x : ℕ} (hx : x ∈ range H) :
    |cutoff H x - mang (n H x)| ≤
      (if (n H x).Prime then Real.log 2 else 0) + (mang (n H x) - thetaTerm (n H x)) := by
  by_cases hp : (n H x).Prime
  · simpa only [cutoff, thetaTerm, ite_eq_left hp, mang, ArithmeticFunction.vonMangoldt_apply_prime hp,
      sub_self, add_zero] using log_diff hx
  · simp only [cutoff, thetaTerm, ite_eq_right hp, zero_sub, abs_neg,
      abs_of_nonneg (mang_pos _), zero_add, sub_zero, le_refl]

def err (H : ℕ) : ℝ :=
  (Nat.primeCounting (4*H):ℝ) * Real.log 2 + 2 * Real.sqrt (4*H) * L H

lemma err_bound (H : ℕ) (hH : 0 < H) :
    (∑ x ∈ range H, |cutoff H x - mang (n H x)|) ≤ err H := by
  apply (sum_le_sum (fun _ hx => one_bound hx)).trans
  rw [sum_add_distrib, err]
  apply add_le_add _ (power_total H hH)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast prime_count H) (Real.log_nonneg (by norm_num))

def cyc (H s : ℕ) (V : Finset ℕ) : ℝ :=
  ∑ x ∈ range H, mang (n H x) * v V ((x+s) % H)

def clip (H s : ℕ) (V : Finset ℕ) : ℝ :=
  ∑ x ∈ (range H).filter (fun x => x+s < H), mang (n H x) * v V ((x+s) % H)

def raw (H s : ℕ) (V : Finset ℕ) : ℝ :=
  ∑ y ∈ V, mang (n H y - 2*s)

lemma shift_weight (H s : ℕ) (hH : 0 < H) (V : Finset ℕ) :
    |L H * (∑ x ∈ P H, v V ((x+s) % H)) - cyc H s V| ≤ err H := by
  rw [P, sum_filter, mul_sum, cyc, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (err_bound H hH))
  intro x _
  have h : L H * (if (n H x).Prime then v V ((x+s) % H) else 0) =
      cutoff H x * v V ((x+s) % H) := by
    by_cases hp : (n H x).Prime <;> simp [hp,cutoff]
  have hv := v_bounds V ((x+s) % H)
  rw [h, ← sub_mul, abs_mul, abs_of_nonneg hv.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hv.2

lemma wrap (H s : ℕ) (hH : 0 < H) (V : Finset ℕ) :
    |cyc H s V - clip H s V| ≤ s * L H := by
  let T := (range H).filter fun x => ¬x+s < H
  have hcard : T.card ≤ s := by
    have hs : T ⊆ Ico (H-s) H := by
      intro x hx
      simp only [T,mem_filter, mem_range] at hx
      rw [mem_Ico]
      omega
    exact (card_le_card hs).trans (by rw [Nat.card_Ico]; omega)
  have hn (x : ℕ) : 0 ≤ mang (n H x) * v V ((x+s) % H) :=
    mul_nonneg (mang_pos _) (v_bounds _ _).1
  rw [cyc, clip, ← sum_filter_add_sum_filter_not _ (fun x => x+s < H), add_sub_cancel_left,
      abs_of_nonneg (sum_nonneg (fun x _ => hn x))]
  calc
    _ ≤ ∑ _x ∈ T, L H := by
      refine sum_le_sum (fun x hx => ?_)
      apply (mul_le_of_le_one_right (mang_pos _) (v_bounds _ _).2).trans
      exact mang_le hH (n_high (mem_filter.mp hx).1)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (L_pos hH).le

lemma clip_eq (H s : ℕ) (V : Finset ℕ) (hv : V ⊆ range H) :
    clip H s V = ∑ y ∈ V.filter (fun y => s ≤ y), mang (n H y - 2*s) := by
  let A := (range H).filter (fun x => x+s < H)
  have he : clip H s V = ∑ x ∈ A.filter (fun x => x+s ∈ V), mang (n H x) := by
    rw [sum_filter, clip]
    refine sum_congr rfl (fun x hx => ?_)
    have hx' := (mem_filter.mp hx).2
    by_cases h : x+s ∈ V <;> simp [Nat.mod_eq_of_lt hx', h, v]
  rw [he]
  refine sum_bij' (fun x _ => x+s) (fun y _ => y-s) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by omega⟩
  · intro y hy
    obtain ⟨hmem,hle⟩ := mem_filter.mp hy
    have ht := mem_range.mp (hv hmem)
    simp only [A, mem_filter, mem_range, Nat.sub_add_cancel hle]
    exact ⟨⟨by omega,ht⟩,hmem⟩
  · intro x _
    omega
  · intro y hy
    exact Nat.sub_add_cancel (mem_filter.mp hy).2
  · intro x _
    congr 1
    unfold n
    omega

lemma head (H s : ℕ) (hH : 0 < H) (V : Finset ℕ) (hv : V ⊆ range H) :
    |raw H s V - clip H s V| ≤ s * L H := by
  let T := V.filter fun y => ¬s ≤ y
  have hs : T ⊆ range s := fun _ hy => mem_range.mpr (lt_of_not_ge (mem_filter.mp hy).2)
  have hcard : T.card ≤ s := (card_le_card hs).trans_eq (card_range s)
  rw [raw, clip_eq H s V hv, ← sum_filter_add_sum_filter_not _ (fun y => s ≤ y), add_sub_cancel_left, abs_of_nonneg (sum_nonneg (fun _ _ => mang_pos _))]
  calc
    _ ≤ ∑ _y ∈ T, L H := by
      refine sum_le_sum (fun y hy => ?_)
      exact mang_le hH ((Nat.sub_le _ _).trans (n_high (hv (mem_filter.mp hy).1)))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (L_pos hH).le

lemma shift_bound (H s : ℕ) (hH : 0 < H) (V : Finset ℕ) (hv : V ⊆ range H) :
    |L H * (∑ x ∈ P H, v V ((x+s) % H)) - raw H s V| ≤ err H + 2*s*L H := by
  apply (abs_sub_le _ (cyc H s V) _).trans
  have hb : |clip H s V - raw H s V| ≤ s * L H := (abs_sub_comm _ _).trans_le (head H s hH V hv)
  have h := (abs_sub_le (cyc H s V) (clip H s V) (raw H s V)).trans
    (add_le_add (wrap H s hH V) hb)
  exact (add_le_add (shift_weight H s hH V) h).trans_eq (by ring)

def budget (K H : ℕ) : ℝ :=
  (4 * (Real.log 4 + 1) * Real.log 2 + (K:ℝ)/2) * (L H)⁻¹ +
    8 * (L H / Real.sqrt (4*H))

lemma grow : Tendsto (fun H : ℕ => (4 * H : ℝ)) atTop atTop := by
  have hm : Tendsto (fun H : ℕ => 4*H) atTop atTop :=
    tendsto_atTop_mono (fun H => show H ≤ 4*H by omega) tendsto_id
  simpa only [Function.comp_def, Nat.cast_mul, Nat.cast_ofNat] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm

lemma budget_zero (K : ℕ) : Tendsto (budget K) atTop (𝓝 0) := by
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp grow
  have ht : Tendsto (fun H : ℕ => L H / Real.sqrt (4*H)) atTop (𝓝 0) := by
    simpa only [L, Function.comp_def, Real.sqrt_eq_rpow, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp grow)
  have hg := ((tendsto_const_nhds (x := 4 * (Real.log 4 + 1) * Real.log 2 + (K:ℝ)/2)).mul
    hl.inv_tendsto_atTop).add ((tendsto_const_nhds (x := (8:ℝ))).mul ht)
  simp only [Pi.inv_apply, mul_zero, add_zero] at hg
  exact hg

lemma count_ev : ∀ᶠ H : ℕ in atTop,
    (Nat.primeCounting (4*H):ℝ) ≤ (Real.log 4 + 1) * (4*H) / L H := by
  filter_upwards [grow.eventually (Chebyshev.eventually_primeCounting_le one_pos)] with H h
  have hi : (4 * H : ℝ) = ((4 * H:ℕ):ℝ) := by norm_cast
  rw [hi, Nat.floor_natCast] at h
  simpa only [L, Nat.cast_mul, Nat.cast_ofNat] using h

lemma budget_eq (K H : ℕ) (hH : 0 < H) :
    ((Real.log 4 + 1) * (4*H) / L H) * Real.log 2 + 2 * Real.sqrt (4*H) * L H +
      2 * ((K:ℝ) * ((4*H:ℝ)/(16*L H^2))) * L H = budget K H * H := by
  have hl := L_pos hH
  have hx : 0 < (4*H:ℝ) := by positivity
  have hs := Real.sqrt_pos_of_pos hx
  unfold budget
  field_simp
  linear_combination 64 * (L H)^2 * Real.sq_sqrt hx.le

lemma sx_le {K l : ℕ} (t : Fin K → Fin l) : (sx t : ℝ) ≤ (K:ℝ) * (2:ℝ)^l := by
  have ht : (sx t) ≤ ∑ _i : Fin K, (2:ℕ)^l :=
    sum_le_sum (fun i _ => Nat.pow_le_pow_right (by decide : 0 < 2) (t i).isLt.le)
  simpa using (show (sx t : ℝ) ≤ ((∑ _i : Fin K, (2:ℕ)^l : ℕ):ℝ) by exact_mod_cast ht)

lemma err_budget {H l K : ℕ} (hH : 0 < H)
    (hc : (Nat.primeCounting (4*H):ℝ) ≤ (Real.log 4 + 1) * (4*H) / L H)
    (hl : (2:ℝ)^l ≤ (4*H:ℝ)/(16*L H^2)) (t : Fin K → Fin l) :
    err H + 2 * sx t * L H ≤ budget K H * H := by
  have hu := (sx_le t).trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg K))
  rw [← budget_eq K H hH,err]
  refine add_le_add (add_le_add ?_ le_rfl) ?_
  · exact mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by norm_num))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (L_pos hH).le

lemma average_bound (H l K : ℕ) (hH : 0 < H) (hl : 0 < l)
    (hc : (Nat.primeCounting (4*H):ℝ) ≤ (Real.log 4 + 1) * (4*H) / L H)
    (hL : (2:ℝ)^l ≤ (4*H:ℝ)/(16*L H^2))
    (V : Finset ℕ) (hv : V ⊆ range H) :
    |L H * avg H l K V - ∑ y ∈ V, vm H l K y| ≤ budget K H * H := by
  have hp : (0:ℝ) < (l:ℝ)^K := by positivity
  have hr : (∑ y ∈ V, vm H l K y) =
      (∑ t : Fin K → Fin l, raw H (sx t) V) / (l:ℝ)^K := by
    simp only [vm, ← sum_div, raw, mang]
    exact congrArg (fun a : ℝ => a / (l:ℝ)^K) (sum_comm)
  rw [hr, avg, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hp,
    div_le_iff₀ hp, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t : Fin K → Fin l, budget K H * H := by
      exact sum_le_sum (fun t _ =>
        (shift_bound H (sx t) hH V hv).trans (err_budget hH hc hL t))
    _ = budget K H * H * (l:ℝ)^K := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      ring

end PTf

theorem prime_transfer (K : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ l : ℕ, 0 < l →
    (2:ℝ)^l ≤ (4*H:ℝ)/(16*Real.log (4*H:ℝ)^2) →
    ∀ V : Finset ℕ, V ⊆ range H →
    |Real.log (4*H:ℝ) * avg H l K V - ∑ y ∈ V, vm H l K y| ≤ ε * (H:ℝ) := by
  filter_upwards [eventually_gt_atTop 0, PTf.count_ev,
    (PTf.budget_zero K).eventually (gt_mem_nhds he)] with H hH hc he'
  intro l hl hL V hv
  exact (PTf.average_bound H l K hH hl hc hL V hv).trans
    (mul_le_mul_of_nonneg_right (le_of_lt he') (Nat.cast_nonneg _))

end LN2
end
end

section
noncomputable section
namespace LN2
open Finset
open scoped Classical

private def bvCount (H : ℕ) (V : Finset ℕ) (i : ℕ) : ℝ :=
  ((range H).filter fun x =>
    decide (x ∈ V) != decide ((x + 2^i) % H ∈ V)).card

private def shifted (H l : ℕ) (V : Finset ℕ) (s : ℕ) : ℝ :=
  ∑ y ∈ range H, E H l y * v V ((y+s) % H)

private lemma circular_sum (H s : ℕ) (hH : 0 < H) (f : ℕ → ℝ) :
    (∑ y ∈ range H, f ((y + s) % H)) = ∑ y ∈ range H, f y := by
  let g : Fin H → Fin H := fun y => ⟨(y.val+s) % H, Nat.mod_lt _ hH⟩
  have hg : Function.Injective g := by
    intro u w huw
    apply Fin.ext
    have hm : u.val + s ≡ w.val + s [MOD H] := congrArg Fin.val huw
    exact ((Nat.ModEq.add_iff_right (Nat.ModEq.refl s)).mp hm).eq_of_lt_of_lt u.isLt w.isLt
  let e : Fin H ≃ Fin H := Equiv.ofBijective g ⟨hg, Finite.surjective_of_injective hg⟩
  have he := Fintype.sum_equiv e
    (fun y : Fin H => f ((y.val+s) % H)) (fun y : Fin H => f y.val) (fun _ => rfl)
  rw [Fin.sum_univ_eq_sum_range (fun y => f ((y+s) % H)), Fin.sum_univ_eq_sum_range f] at he
  exact he

private lemma compare_indicator (H : ℕ) (V : Finset ℕ) (i : ℕ) :
    (∑ y ∈ range H, (v V ((y + 2^i) % H) - v V y)^2) = bvCount H V i := by
  unfold bvCount
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl ?_
  intro y _
  by_cases h1 : y ∈ V <;> by_cases h2 : (y+2^i) % H ∈ V <;> norm_num [v,h1,h2]

private lemma total_boundaries (H M l s : ℕ) (hH : 0 < H) (hlM : l ≤ M)
    (hMl : M ≤ 2*l) (η : ℝ) (hη : 0 < η) (V : Finset ℕ) (hb : b H M V ≤ η*M) :
    (∑ i : Fin l, ∑ y : Fin H,
      (v V ((y.val+s+2^i.val) % H) - v V ((y.val+s) % H))^2)
      ≤ 2*η*(l:ℝ)*H := by
  have hb' : (∑ i ∈ range M, bvCount H V i) ≤ (η*(M:ℝ))*H :=
    (div_le_iff₀ (by exact_mod_cast hH)).mp hb
  have heq (i : ℕ) :
      (∑ y : Fin H, (v V ((y.val+s+2^i) % H) - v V ((y.val+s) % H))^2) = bvCount H V i := by
    rw [Fin.sum_univ_eq_sum_range (fun y => (v V ((y+s+2^i) % H) - v V ((y+s) % H))^2)]
    trans ∑ y ∈ range H, (v V ((((y+s) % H) + 2^i) % H) - v V ((y+s) % H))^2
    · exact sum_congr rfl (fun y _ => by rw [Nat.mod_add_mod])
    · rw [circular_sum H s hH (fun y => (v V ((y + 2^i) % H) - v V y)^2)]
      exact compare_indicator H V i
  simp_rw [heq]
  rw [Fin.sum_univ_eq_sum_range]
  calc
    (∑ i ∈ range l, bvCount H V i) ≤ ∑ i ∈ range M, bvCount H V i :=
      sum_le_sum_of_subset_of_nonneg (range_mono hlM) (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ (η*(M:ℝ))*H := hb'
    _ ≤ 2*η*(l:ℝ)*H := by
      have hm : (M:ℝ) ≤ 2*(l:ℝ) := by exact_mod_cast hMl
      rw [show 2*η*(l:ℝ) = η*(2*(l:ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hη.le) (Nat.cast_nonneg _)

private lemma square_step (H M l s : ℕ) (hH : 0 < H) (hlM : l ≤ M)
    (hMl : M ≤ 2*l) (C η : ℝ) (hC : 0 < C) (hη : 0 < η)
    (hE : (∑ y ∈ range H, (E H l y)^2) ≤ C*H)
    (V : Finset ℕ) (hb : b H M V ≤ η*M) :
    |∑ i : Fin l, (shifted H l V (2^i.val+s) - shifted H l V s)|
      ≤ (l:ℝ)*Real.sqrt (2*C*η)*H := by
  let F : Fin l × Fin H → ℝ := fun w => E H l w.2.val
  let G : Fin l × Fin H → ℝ := fun w =>
    v V ((w.2.val+s+2^w.1.val) % H) - v V ((w.2.val+s) % H)
  have hnum : (∑ i : Fin l, (shifted H l V (2^i.val+s) - shifted H l V s)) =
        ∑ w : Fin l × Fin H, F w * G w := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl ?_
    intro i _
    simp only [shifted, ← sum_sub_distrib]
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl ?_
    intro y _
    dsimp only [F,G]
    rw [← mul_sub, show y.val + (2^i.val+s) = y.val+s+2^i.val by omega]
  have hF : (∑ w : Fin l × Fin H, (F w)^2) ≤ (l:ℝ)*(C*H) := by
    rw [Fintype.sum_prod_type]
    simp only [F, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun y => (E H l y)^2)]
    exact mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
  have hG : (∑ w : Fin l × Fin H, (G w)^2) ≤ 2*η*(l:ℝ)*H := by
    rw [Fintype.sum_prod_type]
    exact total_boundaries H M l s hH hlM hMl η hη V hb
  rw [hnum]
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    (∑ w : Fin l × Fin H, F w * G w)^2
      ≤ (∑ w : Fin l × Fin H, (F w)^2) * (∑ w : Fin l × Fin H, (G w)^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq univ F G
    _ ≤ ((l:ℝ)*(C*H)) * (2*η*(l:ℝ)*H) :=
      mul_le_mul hF hG (by positivity) (by positivity)
    _ = ((l:ℝ)*Real.sqrt (2*C*η)*H)^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*C*η)]
      ring

private lemma split_windows {k l : ℕ} (F : ℕ → ℝ) :
    (∑ t : Fin (k+1) → Fin l, F (sx t)) =
      ∑ t : Fin k → Fin l, ∑ i : Fin l, F (2^i.val + sx t) := by
  let e : (Fin l × (Fin k → Fin l)) ≃ (Fin (k+1) → Fin l) :=
    Fin.consEquiv (fun _ => Fin l)
  rw [← Fintype.sum_prod_type_right
    (fun z : Fin l × (Fin k → Fin l) => F (2^z.1.val + sx z.2))]
  symm
  apply Fintype.sum_equiv e
  intro z
  congr 1
  change 2^z.1.val + sx z.2 = sx (Fin.cons z.1 z.2)
  simp only [sx, Fin.sum_univ_succ (n:=k), Fin.cons_zero, Fin.cons_succ]

private lemma shifted_sum (H l s : ℕ) (hH : 0 < H) (V : Finset ℕ) :
    shifted H l V s = ∑ i : Fin l, ∑ x ∈ P H, v V ((x+(2^i.val+s)) % H) := by
  unfold shifted E
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  rw [sum_eq_single_of_mem ((x + 2^i.val) % H) (mem_range.mpr (Nat.mod_lt _ hH))]
  · simp only [ite_true, one_mul]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  · intro y _ hy
    rw [ite_eq_right (Ne.symm hy), zero_mul]

private lemma avg_split (H l k : ℕ) (hH : 0 < H) (V : Finset ℕ) :
    avg H l (k+1) V = (∑ t : Fin k → Fin l, shifted H l V (sx t))/(l:ℝ)^(k+1) := by
  unfold avg
  congr 1
  rw [split_windows (fun s => ∑ x ∈ P H, v V ((x+s) % H))]
  simp only [shifted_sum H l _ hH V]

private lemma compare_step (H M l k : ℕ) (hH : 0 < H) (hl : 0 < l) (hlM : l ≤ M)
    (hMl : M ≤ 2*l) (C η : ℝ) (hC : 0 < C) (hη : 0 < η)
    (hE : (∑ y ∈ range H, (E H l y)^2) ≤ C*H)
    (V : Finset ℕ) (hb : b H M V ≤ η*M) :
    |avg H l (k+2) V - avg H l (k+1) V| ≤ Real.sqrt (2*C*η)*H/l := by
  let A : ℝ := ∑ t : Fin k → Fin l, ∑ i : Fin l, shifted H l V (2^i.val + sx t)
  let B : ℝ := ∑ t : Fin k → Fin l, shifted H l V (sx t)
  let err (t : Fin k → Fin l) : ℝ :=
    ∑ i : Fin l, (shifted H l V (2^i.val+sx t) - shifted H l V (sx t))
  have hsum : (∑ t : Fin k → Fin l, err t) = A - (l:ℝ)*B := by
    simp [err,A,B,sum_sub_distrib,←mul_sum]
  have hL : 0 < (l:ℝ) := by exact_mod_cast hl
  have hAvg :
      avg H l (k+2) V - avg H l (k+1) V =
        (∑ t : Fin k → Fin l, err t)/(l:ℝ)^(k+2) := by
    rw [avg_split H l (k+1) hH V, avg_split H l k hH V, hsum, split_windows]
    change A/(l:ℝ)^(k+2) - B/(l:ℝ)^(k+1) = (A-(l:ℝ)*B)/(l:ℝ)^(k+2)
    rw [pow_succ (l:ℝ) (k+1)]
    field_simp
  have hen :
      |∑ t : Fin k → Fin l, err t| ≤ (l:ℝ)^k * ((l:ℝ)*Real.sqrt (2*C*η)*H) := by
    calc
      |∑ t : Fin k → Fin l, err t| ≤ ∑ t : Fin k → Fin l, |err t| :=
        abs_sum_le_sum_abs err univ
      _ ≤ ∑ _t : Fin k → Fin l, ((l:ℝ)*Real.sqrt (2*C*η)*H) :=
        sum_le_sum (fun t _ => square_step H M l (sx t) hH hlM hMl C η hC hη hE V hb)
      _ = (l:ℝ)^k * ((l:ℝ)*Real.sqrt (2*C*η)*H) := by
        simp
  rw [hAvg, abs_div, abs_of_pos (pow_pos hL _)]
  apply (div_le_iff₀ (pow_pos hL _)).mpr
  calc
    |∑ t : Fin k → Fin l, err t| ≤ (l:ℝ)^k * ((l:ℝ)*Real.sqrt (2*C*η)*H) := hen
    _ = (Real.sqrt (2*C*η)*H/l)*(l:ℝ)^(k+2) := by
      rw [pow_succ (l:ℝ) (k+1), pow_succ (l:ℝ) k]
      field_simp

theorem compare_avg (H M l K : ℕ) (hH : 0 < H) (hl : 0 < l) (hlM : l ≤ M)
    (hMl : M ≤ 2*l) (hK : 1 ≤ K) (C η : ℝ) (hC : 0 < C) (hη : 0 < η)
    (hE : (∑ y ∈ range H, (E H l y)^2) ≤ C*H)
    (V : Finset ℕ) (hb : b H M V ≤ η*M) :
    |avg H l 1 V - avg H l K V| ≤ K * Real.sqrt (2*C*η) * H / l := by
  let d := Real.sqrt (2*C*η)*H/l
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hh (k : ℕ) : |avg H l 1 V - avg H l (k+1) V| ≤ (k:ℝ)*d := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := compare_step H M l k hH hl hlM hMl C η hC hη hE V hb
      rw [abs_sub_comm] at hs
      calc
        |avg H l 1 V - avg H l (k+1+1) V|
          ≤ |avg H l 1 V - avg H l (k+1) V| + |avg H l (k+1) V - avg H l (k+2) V| :=
            abs_sub_le _ _ _
        _ ≤ (k:ℝ)*d+d := add_le_add ih hs
        _ = ((k+1:ℕ):ℝ)*d := by push_cast; ring
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hK
  have hkeq : K = k+1 := by omega
  rw [hkeq]
  calc
    |avg H l 1 V - avg H l (k+1) V| ≤ (k:ℝ)*d := hh k
    _ ≤ ((k+1:ℕ):ℝ)*d := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hd
    _ = ((k+1:ℕ):ℝ)*Real.sqrt (2*C*η)*H/l := by dsimp [d]; ring

end LN2
end

section
noncomputable section
namespace LN2
open Finset Filter Topology
open scoped Classical


def Smooth : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ H : ℕ in atTop,
    (∑ y ∈ range H, (vm H (ell H) K y - 2)^2) ≤ δ^2 * (H:ℝ)

def Growth : Prop :=
  Tendsto ell atTop atTop ∧
  Tendsto (fun H : ℕ => Real.log (4*H:ℝ)/(ell H:ℝ)) atTop (𝓝 (Real.log 2)) ∧
  ∀ᶠ H : ℕ in atTop, (2:ℝ)^(ell H) ≤ (4*H:ℝ)/(16*Real.log (4*H:ℝ)^2)

theorem vm_avg (H l K : ℕ) (δ : ℝ) (hd : 0 < δ)
    (hvm : (∑ y ∈ range H, (vm H l K y - 2)^2) ≤ δ^2 * (H:ℝ))
    (V : Finset ℕ) (hv : V ⊆ range H) :
    |(∑ y ∈ V, vm H l K y) - 2*(V.card:ℝ)| ≤ δ*H := by
  have hv' : (V.card:ℝ) ≤ H := by exact_mod_cast (card_le_card hv).trans (card_range H).le
  have h : (∑ y ∈ V, (vm H l K y - 2)^2) ≤ δ^2 * (H:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => sq_nonneg _)).trans hvm
  have hs := Finset.sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℝ)) (fun y => vm H l K y - 2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hs
  rw [show (∑ y ∈ V, vm H l K y) - 2*(V.card:ℝ) = (∑ y ∈ V, (vm H l K y - 2))
    by rw [sum_sub_distrib]; simp [mul_comm]]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine hs.trans ?_
  calc
    _ ≤ (H:ℝ)*(δ^2*H) := mul_le_mul hv' h (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    _ = _ := by ring

private theorem cmp_eps_aux (C δ : ℝ) (K : ℕ) (hC : 0 < C)
    (hd : 0 < δ) (hk : 1 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ 2 * (K:ℝ) * Real.sqrt (2*C*η) ≤ δ := by
  let r := δ / (2*(K:ℝ))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r^2 / (2*C), by positivity, ?_⟩
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*C ≠ 0), Real.sqrt_sq hr.le]
  unfold r
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*K ≠ 0)]

theorem cmp_eps (C δ : ℝ) (K : ℕ) (hC : 0 < C) (hd : 0 < δ) (hk : 1 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ ∀ l H : ℕ, 0 < l → ∀ L a b : ℝ, 0 < L → L ≤ 2*l →
      |a-b| ≤ K * Real.sqrt (2*C*η) * H / l → |L*a-L*b| ≤ δ*H := by
  obtain ⟨η,hη,hk'⟩ := cmp_eps_aux C δ K hC hd hk
  refine ⟨η,hη,?_⟩
  intro l H hl L a b hL hLl hab
  rw [← mul_sub,abs_mul,abs_of_pos hL]
  refine (mul_le_mul hLl hab (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = 2*(K:ℝ)*Real.sqrt (2*C*η)*H := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg _)

theorem scaled_test (p m H w V δ ε : ℝ) (hp : 0 < p) (hm : 0 < m) (hH : 0 < H)
    (hw : 0 < w) (hv : 0 ≤ V) (hv' : V ≤ H) (hd : 0 < δ) (he : 8*δ < ε)
    (hq : H ≤ w * p) (ht : |w*p - 2*H| ≤ 2*δ*H)
    (h : ℝ) (hb : |w*(h/m) - 2*V| ≤ 6*δ*H) :
    |h/(p*m) - V/H| < ε := by
  have eq : h/(p*m) - V/H =
      ((w*(h/m)-2*V)*H - (w*p - 2*H)*V)/(w*p*H) := by field_simp; ring
  rw [eq, abs_div, abs_of_pos (by positivity : 0 < w*p*H), div_lt_iff₀ (by positivity)]
  refine lt_of_le_of_lt (abs_sub _ _) ?_
  rw [abs_mul,abs_mul,abs_of_pos hH,abs_of_nonneg hv]
  calc
    _ ≤ 6*δ*H*H + 2*δ*H*H :=
      by exact add_le_add (mul_le_mul_of_nonneg_right hb hH.le) (mul_le_mul ht hv' hv (by positivity))
    _ = 8*δ*(H*H) := by ring
    _ < ε*(w*p*H) := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos he
      (mul_le_mul_of_nonneg_right hq hH.le) (by positivity) (by positivity)

end LN2
end
end

section
namespace LN2
open Filter Topology

theorem cut_cond (ht : Tendsto ell atTop atTop)
    (hlim : Tendsto (fun H : ℕ => Real.log (4*H:ℝ)/(ell H:ℝ)) atTop (𝓝 (Real.log 2)))
    (hpow : ∀ᶠ H : ℕ in atTop, (2:ℝ)^(ell H) ≤ (4*H:ℝ)/(16*Real.log (4*H:ℝ)^2))
    (δ : ℝ) (hδ : 0<δ) (hd : δ≤1) :
    ∀ᶠ M : ℕ in atTop, let H := (2:ℕ)^M; let l := ell H
      0 < l ∧ l ≤ M ∧ M ≤ 2*l ∧ ((M:ℝ)-l ≤ δ*M) ∧
        0 < Real.log (4*H:ℝ) ∧ Real.log (4*H:ℝ) ≤ 2*l := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : Real.log 2 < (1+δ)*Real.log 2 := by
    linarith only [mul_pos hδ h2]
  have hg : Tendsto (fun M : ℕ => (2:ℕ)^M) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k] with M hM
    exact hM.trans (Nat.lt_two_pow_self.le)
  filter_upwards [(ht.comp hg).eventually (eventually_gt_atTop 0),
    (hlim.comp hg).eventually (gt_mem_nhds hu), hg.eventually hpow] with M hp hb hs
  let H := (2:ℕ)^M
  let l := ell H
  change 0 < l at hp
  change Real.log (4*H:ℝ)/(l:ℝ) < (1+δ)*Real.log 2 at hb
  change (2:ℝ)^l ≤ (4*H:ℝ)/(16*Real.log (4*H:ℝ)^2) at hs
  have hlog : Real.log (4*H:ℝ) = ((M:ℝ)+2)*Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), show 4 = (2:ℝ)^2 by norm_num]
    simp only [H, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    ring
  have hlo : 1 ≤ Real.log (4*H:ℝ) := by
    rw [hlog]
    linarith only [Real.log_two_gt_d9, mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) h2.le]
  have hpos : 0 < Real.log (4*H:ℝ) := lt_of_lt_of_le zero_lt_one hlo
  have hle : l ≤ M := by
    have hpow' : (2:ℝ)^l ≤ (H:ℝ) := hs.trans (by
      apply (div_le_iff₀ (by positivity)).mpr
      have hh : (4:ℝ) ≤ 16 * Real.log (4*H:ℝ)^2 := by nlinarith only [hlo]
      exact (mul_comm (4:ℝ) (H:ℝ)).le.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg H)))
    have hnat : (2:ℕ)^l ≤ 2^M := by exact_mod_cast hpow'
    by_contra! he
    exact (Nat.not_lt_of_le hnat) (Nat.pow_lt_pow_right (by decide) he)
  have he := (div_lt_iff₀ (by exact_mod_cast hp : (0:ℝ)<l)).mp hb
  have hm : (M:ℝ)+2 ≤ (1+δ)*l := by
    rw [hlog] at he
    apply le_of_mul_le_mul_right _ h2
    linarith only [he]
  have hh : (1+δ)*(l:ℝ) ≤ 2*l := by
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) l)]
  refine ⟨hp, hle, ?_, ?_, hpos, ?_⟩
  · exact_mod_cast (show (M:ℝ) ≤ 2*l by linarith only [hm, hh])
  · linarith only [hm,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle : (l:ℝ) ≤ M) hδ.le]
  · rw [hlog]
    exact le_trans (mul_le_of_le_one_right (by positivity)
      (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9])) (hm.trans hh)

end LN2
end

section
noncomputable section
namespace LN2
open Finset Filter Topology
open scoped Classical

def Test : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ M : ℕ in atTop,
    let H := (2:ℕ)^M
    0 < (P H).card ∧
    ∀ V : Finset ℕ, V ⊆ range H → b H M V ≤ η*M →
      |(hit H M V:ℝ) / ((P H).card*M:ℝ) - (V.card:ℝ)/H| < ε

theorem close_K (growth : Growth) (smooth : Smooth) (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ H : ℕ in atTop, ∀ V : Finset ℕ, V ⊆ range H →
      |Real.log (4*H:ℝ) * avg H (ell H) K V - 2*(V.card:ℝ)| ≤ 2*δ*H := by
  obtain ⟨K,hk,h⟩ := smooth δ hd
  refine ⟨K,hk,?_⟩
  filter_upwards [h, prime_transfer K δ hd, growth.1.eventually (eventually_gt_atTop 0),
    growth.2.2] with H hsm hp hl hpw V hv
  exact (abs_sub_le _ _ _).trans ((add_le_add (hp (ell H) hl hpw V hv)
    (vm_avg H (ell H) K δ hd hsm V hv)).trans_eq (by ring))

private theorem test_ineq (L p H δ x y z w : ℝ) (hH : 0 < H) (hL : 0 < L)
    (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (hp : |L*p - 2*H| ≤ 2*δ*H) (hxy : |x-y| ≤ δ*p)
    (hyz : |L*y-L*z| ≤ δ*H) (hzw : |L*z-2*w| ≤ 2*δ*H) :
    |L*x - 2*w| ≤ 6*δ*H := by
  have hup : L*p ≤ 3*H := by
    nlinarith only [(abs_le.mp hp).2, mul_le_mul_of_nonneg_right hd' hH.le, hH]
  have h : |L*x - L*y| ≤ 3*δ*H := by
    rw [← mul_sub, abs_mul, abs_of_pos hL]
    exact (mul_le_mul_of_nonneg_left hxy hL.le).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hup hd.le])
  exact (abs_sub_le _ _ _).trans ((add_le_add h ((abs_sub_le _ _ _).trans
    (add_le_add hyz hzw))).trans_eq (by ring))

theorem test (growth : Growth) (smooth : Smooth) : Test := by
  intro ε he
  let δ := min (ε/16) (1/8)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/8 := min_le_right _ _
  have he' : 8*δ < ε := by linarith only [show δ ≤ ε/16 from min_le_left _ _, he]
  obtain ⟨C,hC,hE⟩ := one_energy
  obtain ⟨K,hK,havg⟩ := close_K growth smooth δ hd
  obtain ⟨η,hη,hcmp⟩ := cmp_eps C δ K hC hd hK
  refine ⟨η,hη,?_⟩
  have hg : Tendsto (fun M : ℕ => (2:ℕ)^M) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hE, hg.eventually havg, cut_cond growth.1 growth.2.1 growth.2.2
    δ hd (by linarith only [hd'])] with M hE' ha hc
  let H := (2:ℕ)^M
  let L := Real.log (4*H:ℝ)
  let l := ell H
  have hH : 0 < H := by unfold H; positivity
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  obtain ⟨hl,hlM,hMl,hdM,hL,hLl⟩ := hc
  have hM : 0 < M := hl.trans_le hlM
  have hp := ha (range H) (Subset.refl _)
  change |L * avg H l K (range H) - 2*((range H).card:ℝ)| ≤ 2*δ*H at hp
  rw [avg_univ _ _ _ hH hl, card_range] at hp
  have hq : (H:ℝ) ≤ L * (P H).card := by
    nlinarith only [(abs_le.mp hp).1, mul_le_mul_of_nonneg_right hd' hH'.le, hH']
  have hP : 0 < ((P H).card:ℝ) := pos_of_mul_pos_right (hH'.trans_le hq) hL.le
  refine ⟨by exact_mod_cast hP,?_⟩
  intro V hv hb
  have hV : (V.card:ℝ) ≤ H := by exact_mod_cast (card_le_card hv).trans (card_range H).le
  refine scaled_test _ _ _ L _ δ ε hP (by positivity) hH' hL (Nat.cast_nonneg _) hV
    hd he' hq hp (hit H M V:ℝ) ?_
  rw [← avg_hit]
  have hE'' : (∑ y ∈ range H, (E H l y)^2) ≤ C*H := by
    simpa only [H, Nat.cast_pow, Nat.cast_ofNat] using hE' l hlM
  have hc' := compare_avg H M l K hH hl hlM hMl hK C η hC hη hE'' V hb
  exact test_ineq _ _ _ _ _ _ _ _ hH' hL hd hd' hp (trim_one H M l hl hlM δ hdM V)
    (hcmp l H hl L _ _ hL hLl hc') (ha V hv)

end LN2
end
end

section
noncomputable section
namespace LN2
open Finset Filter Topology
open scoped Classical

theorem twice_top : Tendsto (fun H : ℕ => 2*H) atTop atTop := by
  refine tendsto_atTop_mono (f := fun H : ℕ => H) (fun H => ?_) tendsto_id
  omega

theorem shift_budget (growth : Growth) (K : ℕ) :
    ∀ᶠ H : ℕ in atTop, K * 2^(ell H) ≤ H := by
  have hg : Tendsto (fun H : ℕ => Real.log (4*H:ℝ)) atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    refine tendsto_atTop_mono (f := fun H : ℕ => (H:ℝ)) (fun H => ?_) tendsto_natCast_atTop_atTop
    linarith only [Nat.cast_nonneg (α:=ℝ) H]
  filter_upwards [growth.2.2, hg.eventually (eventually_ge_atTop (K+1:ℝ))] with H he hl
  have hl' : 0 < Real.log (4*H:ℝ) := by linarith only [hl,Nat.cast_nonneg (α:=ℝ) K]
  have ha : 4*(K:ℝ) ≤ 16*Real.log (4*H:ℝ)^2 := by
    nlinarith only [hl, sq_nonneg (Real.log (4*H:ℝ) - 1/2)]
  suffices (K:ℝ)*2^(ell H) ≤ H by exact_mod_cast this
  apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) H)]

private theorem sum_restrict (H : ℕ) (s : Finset ℕ)
    (hs : ∀ y < H, n H y ∈ s) (f : ℕ → ℝ) :
    (∑ y ∈ range H, f (n H y)^2) ≤ ∑ x ∈ s, f x^2 := by
  have hsub : (range H).image (n H) ⊆ s := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hs _ (mem_range.mp hy)
  have hinj : Set.InjOn (n H) (range H) := by
    intro a _ b _ hab
    unfold n at hab
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := fun x => f x^2) hsub
    (fun _ _ _ => sq_nonneg _)
  rwa [sum_image hinj] at h

theorem combine_two (H K : ℕ) (δ : ℝ)
    (d m : ℕ → ℝ) (hb : K*2^(ell H) ≤ H)
    (hid : ∀ y : ℕ, vm H (ell H) K y = d (n H y) + m (n H y))
    (hd : (∑ x ∈ Icc (K*2^(ell H)+1) (4*H), d x ^ 2) ≤ δ^2/16 * ((4*H:ℕ):ℝ))
    (hm : (∑ x ∈ (Icc (K*2^(ell H)+1) (4*H)).filter Odd, (m x - 2)^2) ≤
      δ^2/16 * ((4*H:ℕ):ℝ)) :
    (∑ y ∈ range H, (vm H (ell H) K y - 2)^2) ≤ δ^2 * H := by
  let I := Icc (K*2^(ell H)+1) (4*H)
  have hs : ∀ y < H, n H y ∈ I := by
    intro y hy
    unfold n I
    rw [mem_Icc]
    omega
  have hs' : ∀ y < H, n H y ∈ I.filter Odd := by
    intro y hy
    exact mem_filter.mpr ⟨hs _ hy,H+y,by unfold n; ring⟩
  have hd' := (sum_restrict H I hs d).trans hd
  have hm' := (sum_restrict H _ hs' (fun x => m x - 2)).trans hm
  calc
    _ ≤ ∑ y ∈ range H, (2*d (n H y)^2 + 2*(m (n H y)-2)^2) := by
      refine sum_le_sum fun y _ => ?_
      rw [hid]
      nlinarith only [sq_nonneg (d (n H y) - (m (n H y)-2))]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      push_cast at hd' hm'
      linarith only [hd',hm']

end LN2
end
end

section
noncomputable section
namespace LN2
open Finset Filter Topology
open scoped Classical

private theorem arg_eq (H : ℕ) : Goldbach.Y (2*H) = 4*H := by
  unfold Goldbach.Y
  omega

private theorem ell_eq (H : ℕ) : Goldbach.Linnik.ell (Goldbach.Y (2*H)) = ell H := by
  rw [arg_eq]
  rfl

theorem growth_input : Growth := by
  obtain ⟨ht,hlim,hpow,_⟩ := Goldbach.lk_cutoff_of
  have h4 : Tendsto (fun H : ℕ => 4*H) atTop atTop := by
    refine tendsto_atTop_mono (f := fun H : ℕ => H) (fun H => ?_) tendsto_id
    omega
  refine ⟨ht.comp h4, ?_, ?_⟩
  · change Tendsto (fun H : ℕ => Real.log (4*H:ℝ)/(Goldbach.Linnik.ell (4*H):ℝ))
      atTop (𝓝 (Real.log 2))
    simpa only [Function.comp_def, Nat.cast_mul, Nat.cast_ofNat] using hlim.comp h4
  · filter_upwards [h4.eventually hpow] with H h
    push_cast at h
    exact h

private theorem sum_twice {K l : ℕ} (t : Fin K → Fin l) :
    Goldbach.Linnik.powSum t = 2 * sx t := by
  unfold Goldbach.Linnik.powSum sx
  simp only [mul_sum, pow_succ']

private theorem model_identity (H K y : ℕ) :
    vm H (ell H) K y = Gallagher1975.diffAvg (2*H) K (n H y) +
      Gallagher1975.modelAvg (2*H) K (n H y) := by
  unfold Gallagher1975.diffAvg Gallagher1975.modelAvg vm
  rw [ell_eq]
  simp only [sum_twice, sum_sub_distrib, ← add_div, sub_add_cancel]

theorem smooth_input : Smooth := by
  intro δ hd
  have hd' : 0 < δ^2/16 := by positivity
  obtain ⟨K₁,h₁,hF⟩ := Gallagher1975.fourier_L2_bound (δ^2/16) hd'
  obtain ⟨K₂,_,hM⟩ := Gallagher1975.model_L2_close_to_two (δ^2/16) hd'
  let K := max K₁ K₂
  refine ⟨K, by unfold K; omega, ?_⟩
  filter_upwards [eventually_gt_atTop 0, growth_input.1.eventually (eventually_gt_atTop 0),
    shift_budget growth_input K, twice_top.eventually (hF K (le_max_left _ _)),
    twice_top.eventually (hM K (le_max_right _ _))] with H hH hl hK hf hm
  have hl' : 0 < Goldbach.Linnik.ell (Goldbach.Y (2*H)) := by rwa [ell_eq]
  have hb : K * 2 ^ Goldbach.Linnik.ell (Goldbach.Y (2*H)) < Goldbach.Y (2*H) := by
    rw [ell_eq, arg_eq]
    omega
  have hh := (Gallagher1975.sum_diffAvg_sq_le_integral (2*H) K hl' hb).trans hf
  dsimp only at hm
  rw [ell_eq, arg_eq] at hh hm
  exact combine_two H K δ _ _ hK (model_identity H K) hh hm

end LN2
end
end

theorem Conjectures.TriangleLogSaving.Ln2 : (
open scoped Classical in
let b := fun (m : ℕ) (V : Finset ℕ) =>
 let h : ℕ := 2^m
 (∑ i ∈ Finset.range m, (((Finset.range h).filter fun x =>
   decide (x ∈ V) != decide ((x+2^i) % h ∈ V)).card:ℝ))/h
∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
let H : ℕ := 2^M
let N := 4*H
let G := Finset.range H
let n := fun x : ℕ => N/2+2*x+1
let P := G.filter fun x => (n x).Prime
let D := (Finset.range M).image (fun i => 2^i : ℕ → ℕ)
0 < P.card ∧ ∀ V : Finset ℕ, V ⊆ G → b M V ≤ η*M →
let hit := ((P ×ˢ D).filter fun p => (p.1+p.2) % H ∈ V).card
|(hit:ℝ)/((P.card:ℝ)*M) - (V.card:ℝ)/H| < ε
) := by
  have ht := LN2.test LN2.growth_input LN2.smooth_input
  intro b ε he
  obtain ⟨η,hη,h⟩ := ht ε he
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨η,hη,max 1 N,le_max_left _ _,?_⟩
  intro M hM
  dsimp only
  have hq : 4 * (2:ℕ)^M / 2 = 2 * 2^M := by omega
  rw [hq]
  exact hN M ((le_max_right _ _).trans hM)
