import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticFengLiuBoxes
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticFengLiuHeight

namespace KawadaWooley.QuinticFengLiu
open Filter Finset QuinticBilinear
noncomputable section
open scoped Classical

/-- The local balanced estimate needed for the two long Vaughan sums.
The restrictions below are all on the displayed dyadic block. -/
def balancedInput (d j : ℕ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ P : ℝ in atTop, ∀ (α : ℝ) (r q B M U Y V : ℕ) (a b : ℕ→ℂ),
    0≤α → 0<q → r.Coprime q → height P q |α-(r:ℝ)/q|≤P^(15/16:ℝ) →
    ⌊P⌋₊≤B → (B:ℝ)≤2*P → M<U → U≤ min B (2*M) → Y<V → V≤ min B (2*Y) →
    P/4<(M:ℝ)*Y → (M:ℝ)*Y≤2*P → P^(1/16:ℝ)/10000≤M → P^(1/16:ℝ)/10000≤Y →
    (M:ℝ)≤10000*P^(15/16:ℝ) → (Y:ℝ)≤10000*P^(15/16:ℝ) →
    (∀ m∈Ioc M U,¬m.Coprime q → a m=0) → (∀ n∈Ioc Y V,¬n.Coprime q → b n=0) →
    (∑ m∈Ioc M U,‖a m‖^2)≤2*(M:ℝ)*(1+Real.log (2*P))^3 →
    (∑ n∈Ioc Y V,‖b n‖^2)≤2*(Y:ℝ)*(1+Real.log (2*P))^3 →
    ‖rectangle ⌊P⌋₊ B M U Y V α a b‖ ≤ C*(q.divisors.card:ℝ)^d*
        (1+Real.log (2*P))^j*weakRen P (height P q |α-(r:ℝ)/q|)

/-- A single choice of short-factor cutoff gives the prescribed size on
both small and large blocks, with every floor accounted for. -/
theorem vaughan_threshold : ∀ᶠ P : ℝ in atTop, ∃ T : ℕ,
    0<T ∧ P^(1/16:ℝ)/2000≤T ∧ (T:ℝ)≤P^(1/16:ℝ)/1000 ∧ T≤⌊P⌋₊ ∧ T*T*T≤⌊P⌋₊ := by
  have he := (tendsto_rpow_atTop (show 0<(1/16:ℝ) by norm_num)).eventually_ge_atTop 2000
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with P hh hP
  let X := P^(1/16:ℝ)/1000
  let T := ⌊X⌋₊
  have hX : 2≤X := by dsimp [X];linarith
  have ht : (T:ℝ)≤X := Nat.floor_le (by linarith)
  have ht' : X<(T:ℝ)+1 := Nat.lt_floor_add_one _
  have hp := zero_lt_one.trans_le hP
  have hl : (T:ℝ)≤P^(1/16:ℝ) := by dsimp [X] at ht;linarith
  have hc : ((T*T*T:ℕ):ℝ)≤P := by
    push_cast
    rw [show (T:ℝ)*T*T=(T:ℝ)^3 by ring]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg T) hl 3).trans
    rw [←Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_self_of_one_le hP (by norm_num)
  exact ⟨T,Nat.floor_pos.mpr (by linarith),by dsimp [X] at ht';linarith,ht,
    Nat.le_floor (hl.trans (Real.rpow_le_self_of_one_le hP (by norm_num))),Nat.le_floor hc⟩

end
end KawadaWooley.QuinticFengLiu
