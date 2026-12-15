import Conjectures.Goldbach.Anon16Fermat7p11.Part9FSeven

noncomputable section
namespace F711.D4
open NumberField

/-- Forward differences of a coordinate restricted to multiples of a point. -/
def diff (f : ℕ → 𝓞 K) : ℕ → ℕ → 𝓞 K
  | 0, i => f i
  | n+1, i => diff f n (i+1) - diff f n i

theorem diff_period {f : ℕ → 𝓞 K} (h : ∀ i, f (i+7) = f i) (n i : ℕ) :
    diff f n (i+7) = diff f n i := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih =>
    rw [diff,diff,show i+7+1 = i+1+7 by omega,ih,ih]

set_option maxHeartbeats 600000 in
theorem period_relation {f : ℕ → 𝓞 K} (h : ∀ i, f (i+7) = f i) (n : ℕ) :
    7 * diff f (n+1) 0 =
      -(7*(3*diff f (n+2) 0 + 5*diff f (n+3) 0 + 5*diff f (n+4) 0 +
        3*diff f (n+5) 0 + diff f (n+6) 0) + diff f (n+7) 0) := by
  have ht := diff_period h n 0
  simp only [diff]
  linear_combination ht

theorem prime_π : Prime π₇ :=
  Ideal.prime_of_irreducible_absNorm_span
    (show Irreducible (Ideal.absNorm prime7) by
      rw [size7]; exact (Nat.prime_iff.mp (by decide : Nat.Prime 7)).irreducible)

/-- A period-seven sequence which gains a factor of the uniformizer at
each difference is constant at the first step. The six extra differences
in the last term absorb the ramification index three. -/
theorem constant_step {f : ℕ → 𝓞 K} (h : ∀ i, f (i+7) = f i)
    (hd : ∀ n, π₇^n ∣ diff f n 0) : f 1 = f 0 := by
  have improve (m : ℕ) : ∀ n : ℕ, π₇^(m+n+1) ∣ diff f (n+1) 0 := by
    induction m with
    | zero => simpa only [zero_add] using fun n => hd (n+1)
    | succ m ih =>
      intro n
      let a := m.succ+n+1
      have step (j : ℕ) : π₇^a ∣ diff f (n+j+2) 0 :=
        (pow_dvd_pow π₇ (show a ≤ m+(n+j+1)+1 by unfold a; omega)).trans (ih (n+j+1))
      have hlast : π₇^(a+3) ∣ diff f (n+7) 0 :=
        (pow_dvd_pow π₇ (show a+3 ≤ m+(n+6)+1 by unfold a; omega)).trans (ih (n+6))
      have h7 : π₇^3 ∣ (7 : 𝓞 K) := by
        rw [ramification]
        exact ε_unit.mul_right_dvd.mpr (dvd_refl _)
      have hmul : π₇^(a+3) ∣ 7 * diff f (n+1) 0 := by
        rw [period_relation h]
        apply dvd_neg.mpr
        apply dvd_add _ hlast
        rw [pow_add,mul_comm (π₇^a)]
        exact mul_dvd_mul h7 (dvd_add (dvd_add (dvd_add (dvd_add
          (dvd_mul_of_dvd_right (step 0) 3) (dvd_mul_of_dvd_right (step 1) 5))
          (dvd_mul_of_dvd_right (step 2) 5)) (dvd_mul_of_dvd_right (step 3) 3)) (step 4))
      rw [pow_add,ramification,← mul_assoc,mul_comm (π₇^a),mul_assoc] at hmul
      exact dvd_trans (dvd_mul_right _ _) ((mul_dvd_mul_iff_left
        (by norm_num : (7 : 𝓞 K) ≠ 0)).mp hmul)
  by_contra hne
  have hf := FiniteMultiplicity.of_prime_left prime_π (sub_ne_zero.mpr hne)
  let e := multiplicity π₇ (f 1-f 0)
  exact hf.not_pow_dvd_of_multiplicity_lt (show e < e+0+1 by omega) (improve e 0)

section
variable {G A : Type} [AddCommGroup G] [AddCommGroup A]

/-- Coordinate functions on a subgroup that specialize to the identity.
The difference quotient must stay in the same family of functions. -/
structure Chart (H : AddSubgroup G) where
  regular : Set (H → 𝓞 K)
  sep : ∀ x : H, (∀ f ∈ regular, f x = f 0) → x = 0
  step : ∀ (x : H) (f : H → 𝓞 K), f ∈ regular →
    ∃ g ∈ regular, ∀ z, f (z+x) - f z = π₇ * g z

theorem chart_differences {H : AddSubgroup G} (C : Chart H) (x : H)
    {f : H → 𝓞 K} (hf : f ∈ C.regular) (n : ℕ) :
    ∃ g ∈ C.regular, ∀ i : ℕ, diff (fun j => f (j • x)) n i = π₇^n * g (i • x) := by
  induction n with
  | zero => exact ⟨f,hf,by simp [diff]⟩
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := ih
    obtain ⟨u,hu,hs⟩ := C.step x g hg
    refine ⟨u,hu,fun i => ?_⟩
    rw [diff,he,he,add_smul,one_smul,← mul_sub,hs,pow_succ,mul_assoc]

theorem chart_no_seven {H : AddSubgroup G} (C : Chart H) (x : H)
    (h : (7:ℕ) • x = 0) : x = 0 := by
  apply C.sep
  intro f hf
  have hp (i : ℕ) : f ((i+7) • x) = f (i • x) := by rw [add_smul,h,add_zero]
  have hd (n : ℕ) : π₇^n ∣ diff (fun j => f (j • x)) n 0 := by
    obtain ⟨g,_,he⟩ := chart_differences C x hf n
    exact ⟨_, he 0⟩
  simpa only [one_smul,zero_smul] using constant_step (f := fun j => f (j • x)) hp hd

/-- It suffices to clear denominators on one finite cyclic subgroup at a
time. No uniform denominator for the entire kernel is required. -/
def KernelCharts (red : G →+ A) : Prop :=
  ∀ P : G, red P = 0 → IsOfFinAddOrder P → Nonempty (Chart (AddSubgroup.zmultiples P))

theorem no_seven_of_reduction (red : G →+ A) (order : Nat.card A = 7^5+1)
    (C : KernelCharts red) (P : G) (h : (7:ℤ) • P = 0) : P = 0 := by
  have h7 : (7:ℕ) • P = 0 := by exact_mod_cast h
  have hz : red P = 0 := by
    have he : Nat.card A • red P = 0 := card_nsmul_eq_zero'
    rw [order,add_smul,one_smul,pow_succ,mul_smul,← map_nsmul,h7,map_zero,
      smul_zero,zero_add] at he
    exact he
  obtain ⟨D⟩ := C P hz (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨7,by decide,h7⟩)
  let x : AddSubgroup.zmultiples P := ⟨P,1,one_zsmul P⟩
  have hx : (7:ℕ) • x = 0 := Subtype.ext h7
  exact congrArg Subtype.val (chart_no_seven D x hx)

end
end F711.D4
end
