import Mathlib

noncomputable section

namespace MS19BP14

open Polynomial

def orbit : ℕ → ℤ[X]
  | 0 => 0
  | i + 1 => (orbit i)^2 + X

theorem orbit_step (i : ℕ) : orbit (i+1) = orbit i ^ 2 + X := by
  rw [orbit]

def eqn (k n : ℕ) := orbit (k+n+1) + orbit (k+1)

theorem orbit_degree (k : ℕ) :
    (orbit (k+1)).Monic ∧ (orbit (k+1)).natDegree = 2^k := by
  induction k with
  | zero => simp [orbit, monic_X]
  | succ k ih =>
    have hh : (X : ℤ[X]).natDegree < (orbit (k+1) ^ 2).natDegree := by
      rw [natDegree_X, natDegree_pow, ih.2]
      have hp : 0 < (2 : ℕ)^k := by positivity
      omega
    rw [orbit_step (k+1)]
    refine ⟨(ih.1.pow 2).add_of_left (degree_lt_degree hh), ?_⟩
    rw [natDegree_add_eq_left_of_natDegree_lt hh, natDegree_pow, ih.2, pow_succ, Nat.mul_comm]

theorem eqn_degree (k n : ℕ) (hn : 0 < n) :
    (eqn k n).Monic ∧ (eqn k n).natDegree = 2^(k+n) := by
  have hh : (orbit (k+1)).natDegree < (orbit (k+n+1)).natDegree := by
    rw [(orbit_degree k).2, (orbit_degree (k+n)).2]
    exact pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (by omega)
  exact ⟨(orbit_degree (k+n)).1.add_of_left (degree_lt_degree hh),
    (natDegree_add_eq_left_of_natDegree_lt hh).trans (orbit_degree (k+n)).2⟩

def u (a : ℂ) (i : ℕ) := aeval a (orbit i)
def d (a : ℂ) (i : ℕ) := aeval a (derivative (orbit i))

theorem u_zero (a : ℂ) : u a 0 = 0 := by simp [u, orbit]
theorem d_zero (a : ℂ) : d a 0 = 0 := by simp [d, orbit]

theorem u_next (a : ℂ) (i : ℕ) : u a (i+1) = u a i ^ 2 + a := by
  simp only [u, orbit_step, map_add, map_pow, aeval_X]

theorem d_next (a : ℂ) (i : ℕ) : d a (i+1) = 2 * u a i * d a i + 1 := by
  simp only [d, u, orbit_step, map_add, derivative_sq, derivative_X,
    map_mul, map_ofNat, map_one]

theorem integral_two : IsIntegral ℤ (2 : ℂ) := by
  simpa using (isIntegral_natCast (R := ℤ) (B := ℂ) 2)

theorem integral_orbit {a : ℂ} (ha : IsIntegral ℤ a) (i : ℕ) :
    IsIntegral ℤ (u a i) ∧ IsIntegral ℤ (d a i) := by
  induction i with
  | zero =>
    rw [u_zero, d_zero]
    exact ⟨isIntegral_zero, isIntegral_zero⟩
  | succ i ih =>
    rw [u_next, d_next]
    exact ⟨(ih.1.pow 2).add ha, ((integral_two.mul ih.1).mul ih.2).add isIntegral_one⟩

theorem parity {a : ℂ} (ha : IsIntegral ℤ a) (i : ℕ) :
    ∃ w : ℂ, IsIntegral ℤ w ∧ u a i * d a i = u a i + 2*w := by
  cases i with
  | zero => exact ⟨0, isIntegral_zero, by simp [u_zero]⟩
  | succ i =>
    obtain ⟨hu, hd⟩ := integral_orbit ha i
    refine ⟨u a (i+1) * u a i * d a i,
      (((integral_orbit ha (i+1)).1).mul hu).mul hd, ?_⟩
    rw [d_next]
    ring

theorem impossible_half (c : ℂ) (hc : IsIntegral ℤ c) (he : 2*c = 1) : False := by
  have hq : c ∈ Set.range (Rat.cast : ℚ → ℂ) := by
    refine ⟨1/2, ?_⟩
    push_cast
    linear_combination -he / 2
  obtain ⟨z, hz⟩ := hc.mem_range_ratCast_iff.mp hq
  rw [← hz] at he
  have h : (2 : ℤ)*z = 1 := by exact_mod_cast he
  omega

theorem parity_contra {x y a w : ℂ}
    (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) (ha : IsIntegral ℤ a)
    (hw : IsIntegral ℤ w) (hA : x^2 + y^2 + 2*a = 0) (hB : x+y+1+2*w = 0) :
    False := by
  apply impossible_half (x*y-a-2*(w+w^2))
    (((hx.mul hy).sub ha).sub (integral_two.mul (hw.add (hw.pow 2))))
  linear_combination (x+y-1-2*w) * hB - hA

theorem simple (k n : ℕ) (hn : 0 < n) (a : ℂ)
    (hr : u a (k+n+1) + u a (k+1) = 0) :
    d a (k+n+1) + d a (k+1) ≠ 0 := by
  have ha : IsIntegral ℤ a := by
    refine ⟨eqn k n, (eqn_degree k n hn).1, ?_⟩
    rw [← aeval_def]
    unfold eqn
    rw [map_add]
    exact hr
  obtain ⟨v, hv, ev⟩ := parity ha (k+n)
  obtain ⟨w, hw, ew⟩ := parity ha k
  intro hd
  rw [u_next a (k+n), u_next a k] at hr
  rw [d_next a (k+n), d_next a k] at hd
  apply parity_contra (integral_orbit ha (k+n)).1 (integral_orbit ha k).1 ha (hv.add hw)
  · linear_combination hr
  · linear_combination hd / 2 - ev - ew

def quad {B : Type} [CommRing B] (c z : B) := z^2 + c

theorem even_iter {B : Type} [CommRing B] (c y : B) (n : ℕ) (hn : 0 < n) :
    (quad c)^[n] (-y) = (quad c)^[n] y := by
  cases n with
  | zero => omega
  | succ i =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h : quad c (-y) = quad c y := by simp only [quad, neg_sq]
    rw [h]

theorem u_iter (a : ℂ) (i : ℕ) : u a i = (quad a)^[i] 0 := by
  induction i with
  | zero => exact u_zero a
  | succ i ih =>
    rw [u_next, ih, Function.iterate_succ_apply', quad]

def per (k : ℕ) (a : ℂ) :=
  Function.minimalPeriod (quad a) (-((quad a)^[k+1] 0))

theorem returns (k n : ℕ) (hn : 0 < n) (a : ℂ) :
    u a (k+n+1) + u a (k+1) = 0 ↔ per k a ∣ n := by
  unfold per
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  change _ ↔ (quad a)^[n] (-((quad a)^[k+1] 0)) = -((quad a)^[k+1] 0)
  rw [even_iter a ((quad a)^[k+1] 0) n hn, add_eq_zero_iff_eq_neg, u_iter, u_iter,
    show k+n+1 = n+(k+1) by omega, Function.iterate_add_apply]

def poly (k n : ℕ) : ℂ[X] := (eqn k n).map (algebraMap ℤ ℂ)

theorem eval_poly (k n : ℕ) (a : ℂ) :
    (poly k n).eval a = u a (k+n+1) + u a (k+1) := by
  simp only [poly, eval_map_algebraMap, eqn, map_add, u]

theorem eval_diff (k n : ℕ) (a : ℂ) :
    (derivative (poly k n)).eval a = d a (k+n+1) + d a (k+1) := by
  simp only [poly, derivative_map, eval_map_algebraMap, eqn, map_add, d]

theorem sep (k n : ℕ) (hn : 0 < n) : (poly k n).Separable := by
  rw [Polynomial.separable_def,
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) (K := ℂ)]
  intro a
  change (poly k n).eval a ≠ 0 ∨ (derivative (poly k n)).eval a ≠ 0
  rw [eval_poly, eval_diff]
  by_cases h : u a (k+n+1) + u a (k+1) = 0
  · exact Or.inr (simple k n hn a h)
  · exact Or.inl h

open scoped Classical

def allRoots (k n : ℕ) : Finset ℂ := (poly k n).roots.toFinset
def exactRoots (k n : ℕ) := (allRoots k n).filter fun a => per k a = n

theorem mem_all (k n : ℕ) (hn : 0 < n) (a : ℂ) :
    a ∈ allRoots k n ↔ per k a ∣ n := by
  have hmon : (poly k n).Monic := (eqn_degree k n hn).1.map _
  rw [allRoots, Multiset.mem_toFinset, Polynomial.mem_roots hmon.ne_zero,
    Polynomial.IsRoot.def, eval_poly, returns k n hn]

theorem mem_exact (k n : ℕ) (hn : 0 < n) (a : ℂ) :
    a ∈ exactRoots k n ↔ per k a = n := by
  rw [exactRoots, Finset.mem_filter, mem_all k n hn]
  exact ⟨And.right, fun h => ⟨dvd_of_eq h, h⟩⟩

theorem all_card (k n : ℕ) (hn : 0 < n) :
    (allRoots k n).card = 2^(k+n) := by
  rw [allRoots, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (sep k n hn)),
    ← (IsAlgClosed.splits (poly k n)).natDegree_eq_card_roots, poly,
    (eqn_degree k n hn).1.natDegree_map, (eqn_degree k n hn).2]

theorem sum_card (k n : ℕ) (hn : 0 < n) :
    ∑ j ∈ n.divisors, ((exactRoots k j).card : ℤ) = (2 : ℤ)^(k+n) := by
  have hm : (allRoots k n : Set ℂ).MapsTo (per k) n.divisors := by
    intro a ha
    exact Nat.mem_divisors.mpr ⟨(mem_all k n hn a).mp ha, hn.ne'⟩
  have hc : (allRoots k n).card = ∑ j ∈ n.divisors, (exactRoots k j).card := by
    rw [Finset.card_eq_sum_card_fiberwise hm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have he : ((allRoots k n).filter fun a => per k a = j) = exactRoots k j := by
      ext a
      rw [Finset.mem_filter, mem_all k n hn, mem_exact k j (Nat.pos_of_mem_divisors hj)]
      refine ⟨And.right, fun h => ⟨?_, h⟩⟩
      rw [h]
      exact (Nat.mem_divisors.mp hj).1
    rw [he]
  rw [all_card k n hn] at hc
  rw [← Nat.cast_sum, ← hc, Nat.cast_pow, Nat.cast_ofNat]

theorem exact_card (k n : ℕ) (hn : 0 < n) :
    ((exactRoots k n).card : ℤ) =
      ∑ j ∈ n.divisors, ArithmeticFunction.moebius (n/j) * (2 : ℤ)^(k+j) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => ((exactRoots k i).card : ℤ))
    (g := fun i => (2 : ℤ)^(k+i))).mp (sum_card k) n hn
  exact h.symm.trans (Nat.sum_divisorsAntidiagonal' (n := n) (fun i j =>
    ArithmeticFunction.moebius i * (2 : ℤ)^(k+j)))

abbrev Series := MvPowerSeries (Fin 2) ℂ

def shift (a : ℂ) : Series := MvPowerSeries.C a + MvPowerSeries.X 1

def slope (s : Series) : ℂ :=
  MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (1 : Fin 2) s)

theorem slope_coeff (s : Series) :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) s = slope s := by
  simpa only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, zero_add,
    Finsupp.zero_apply, Nat.cast_zero, mul_one, slope] using
    (MvPowerSeries.coeff_pderiv (i := (1 : Fin 2)) s 0).symm

theorem slope_add (s t : Series) : slope (s+t) = slope s + slope t := by
  simp only [slope, map_add]

theorem slope_sq (s : Series) :
    slope (s^2) = 2 * MvPowerSeries.constantCoeff s * slope s := by
  simp [slope, map_ofNat]
  exact (mul_assoc _ _ _).symm

theorem shift_data (a : ℂ) :
    MvPowerSeries.constantCoeff (shift a) = a ∧ slope (shift a) = 1 := by
  simp [shift, slope]

def W : Series := MvPowerSeries.X 0

theorem input_data (t : Series) (ht : t ∈ ({W,W^2} : Set Series)) :
    MvPowerSeries.constantCoeff t = 0 ∧ slope t = 0 := by
  have hw : MvPowerSeries.constantCoeff W = 0 := MvPowerSeries.constantCoeff_X _
  have hd : slope W = 0 := by
    unfold slope W
    rw [MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero]
  rcases Set.mem_insert_iff.mp ht with h | h
  · rw [h]
    exact ⟨hw, hd⟩
  · have h' : t = W^2 := h
    rw [h', slope_sq, map_pow, hw]
    simp

def lifted (a : ℂ) (t : Series) (k : ℕ) : Series :=
  (quad (shift a))^[k] (t + shift a)

theorem lift_data (a : ℂ) (t : Series) (ht : t ∈ ({W,W^2} : Set Series)) (k : ℕ) :
    MvPowerSeries.constantCoeff (lifted a t k) = u a (k+1) ∧
      slope (lifted a t k) = d a (k+1) := by
  obtain ⟨hc, hs⟩ := shift_data a
  induction k with
  | zero =>
    obtain ⟨htc, hts⟩ := input_data t ht
    change MvPowerSeries.constantCoeff (t + shift a) = u a (0+1) ∧
      slope (t + shift a) = d a (0+1)
    rw [map_add, slope_add, hc, hs, htc, hts, u_next, d_next, u_zero]
    simp
  | succ k ih =>
    have step : lifted a t (k+1) = (lifted a t k)^2 + shift a :=
      Function.iterate_succ_apply' (quad (shift a)) k (t + shift a)
    rw [step, map_add, map_pow, slope_add, slope_sq, hc, hs, ih.1, ih.2,
      u_next a (k+1), d_next a (k+1)]
    exact ⟨rfl, rfl⟩

def ret (k n : ℕ) (a : ℂ) (t : Series) : Series :=
  (quad (shift a))^[n] (-(lifted a t k)) + lifted a t k

theorem ret_data (k n : ℕ) (hn : 0 < n) (a : ℂ) (t : Series)
    (ht : t ∈ ({W,W^2} : Set Series)) :
    MvPowerSeries.constantCoeff (ret k n a t) = u a (k+n+1) + u a (k+1) ∧
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) (ret k n a t) =
      d a (k+n+1) + d a (k+1) := by
  have e : ret k n a t = lifted a t (k+n) + lifted a t k := by
    rw [ret, even_iter (shift a) (lifted a t k) n hn]
    unfold lifted
    rw [Nat.add_comm k n, Function.iterate_add_apply]
  obtain ⟨h₁, h₂⟩ := lift_data a t ht (k+n)
  obtain ⟨h₃, h₄⟩ := lift_data a t ht k
  rw [e, slope_coeff, map_add, slope_add, h₁, h₂, h₃, h₄]
  exact ⟨rfl, rfl⟩

theorem branch (k n : ℕ) (hn : 0 < n) (a : ℂ) (ha : a ∈ exactRoots k n)
    (t : Series) (ht : t ∈ ({W,W^2} : Set Series)) :
    MvPowerSeries.constantCoeff (ret k n a t) = 0 ∧
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) (ret k n a t) ≠ 0 ∧
    ∀ j : ℕ, 0 < j → j < n → IsUnit (ret k j a t) := by
  have hp := (mem_exact k n hn a).mp ha
  have hz := (returns k n hn a).mpr (dvd_of_eq hp)
  obtain ⟨h₀, h₁⟩ := ret_data k n hn a t ht
  rw [h₀, h₁]
  refine ⟨hz, simple k n hn a hz, ?_⟩
  intro j hj hlt
  rw [MvPowerSeries.isUnit_iff_constantCoeff, (ret_data k j hj a t ht).1,
    isUnit_iff_ne_zero]
  intro he
  have hd := (returns k j hj a).mp he
  rw [hp] at hd
  exact (Nat.not_le.mpr hlt) (Nat.le_of_dvd hj hd)

end MS19BP14

end

theorem Conjectures.Erdos.Ms19BranchParameters : (by
  classical
  exact
    let M := MvPowerSeries (Fin 2) ℂ
    let S := PowerSeries ℂ
    let X : S := PowerSeries.X
    let W : M := MvPowerSeries.X 0
    let V : M := MvPowerSeries.X 1
    let f := fun (a z : ℂ) => z^2+a
    let period := fun (k : ℕ) (a : ℂ) =>
      Function.minimalPeriod (f a) (-((f a)^[k+1] 0))
    let R := fun (k n : ℕ) (a : ℂ) (t : M) =>
      let c : M := MvPowerSeries.C a + V
      let g := fun z : M => z^2+c
      let y := g^[k] (t+c)
      g^[n] (-y) + y
    ∀ k n : ℕ, 0 < n →
    ∃ A : Finset ℂ, (∀ a : ℂ, (a ∈ A ↔ period k a = n)) ∧
      (A.card : ℤ) = ∑ j ∈ n.divisors, ArithmeticFunction.moebius (n/j) * (2 : ℤ)^(k+j) ∧
      ∀ a ∈ A, ∀ t ∈ ({W,W^2} : Set M),
        MvPowerSeries.constantCoeff (R k n a t) = 0 ∧
        MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) (R k n a t) ≠ 0 ∧
        ∀ j : ℕ, 0 < j → j < n → IsUnit (R k j a t)) := by
  classical
  exact fun k n hn =>
    ⟨MS19BP14.exactRoots k n, MS19BP14.mem_exact k n hn,
      MS19BP14.exact_card k n hn, MS19BP14.branch k n hn⟩
