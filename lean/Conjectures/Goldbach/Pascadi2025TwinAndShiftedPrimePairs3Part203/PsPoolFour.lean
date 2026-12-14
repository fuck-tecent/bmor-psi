import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCount
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPoolFour

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from WuPoolFour, WuPoolScalar and WuPoolFinalPrime,
Goldbach-Proofs contributors, Tazocin with Codex assistance,
revision 179912877bbcea1146409ff2eb00f3fa9d2e7521, including the central
moment method of ChenPoolDouble in WeakChenUnrestrictedComplementMass.
The marked primes here are three independent coordinates, with no ordering.
Use a slightly larger open upper endpoint and count the final prime
inclusively to handle both closed boundaries of the new pool.
-/
noncomputable section
namespace PS
open Filter Finset ChenP3
open scoped Topology Classical
open WuChen.Pool (xp wp avg mass mass_limit mass_close moment moment_close tendsto_of_close
  scale scale_nonneg PNT harmonic_fiber xp_mul mem_block to_card)

namespace Four

private def upper : ℝ := 24985001/100000000
private def center : ℝ := 2073/10000
private def base : ℝ := 1 - 3*center
private def edge : ℝ := 1 - 3*upper
private def poly4 (x y z : ℝ) :=
  1/base + (x+y+z-3*center)/base^2 + (x+y+z-3*center)^2 / (base^2 * edge)

private theorem reciprocal_quad (d s e : ℝ) (hd : 0 < d) (he : 0 < e) (h : e ≤ d-s) :
    1/(d-s) ≤ 1/d + s/d^2 + s^2/(d^2*e) := by
  have hh := he.trans_le h
  calc
    _ = 1/d + s/d^2 + s^2/(d^2*(d-s)) := by field_simp; ring
    _ ≤ _ := by gcongr

private theorem four_bound {x y z : ℝ} (hx : x ≤ upper) (hy : y ≤ upper) (hz : z ≤ upper) :
    1/(1-x-y-z) ≤ poly4 x y z := by
  rw [show 1-x-y-z = base - (x+y+z-3*center) by unfold base; ring]
  exact reciprocal_quad _ _ _ (by norm_num [base,center]) (by norm_num [edge,upper])
    (by unfold base edge; linarith)

private def price4 (L M V : ℝ) : ℝ :=
  L^3/base + 3*M*L^2/base^2 + (3*V*L^2+6*M^2*L)/(base^2*edge)

private def limit4 : ℝ :=
  price4 (Real.log (upper/b)) (upper-b-center*Real.log (upper/b))
    ((upper^2-b^2)/2-2*center*(upper-b)+center^2*Real.log (upper/b))

private theorem log_bounds :
    3856625/10000000 ≤ Real.log (upper/b) ∧ Real.log (upper/b) ≤ 3856626/10000000 := by
  have hl := Real.sum_range_le_log_div (x := 7995201/41974801) (by norm_num) (by norm_num) 6
  have hu := Real.log_div_le_sum_range_add (x := 7995201/41974801) (by norm_num) (by norm_num) 6
  rw [show ((1:ℝ)+7995201/41974801)/(1-7995201/41974801) = upper/b
    by norm_num [upper,b]] at hl hu
  norm_num [Finset.sum_range_succ] at hl hu
  constructor <;> linarith

private theorem limit4_bound : limit4 < 0.154279 := by
  let L := Real.log (upper/b)
  let M := upper-b-center*L
  let V := (upper^2-b^2)/2-2*center*(upper-b)+center^2*L
  obtain ⟨hl,hu⟩ := log_bounds
  change 3856625/10000000 ≤ L at hl
  change L ≤ 3856626/10000000 at hu
  have h0 : 0 < L := lt_of_lt_of_le (by norm_num) hl
  have hM : M ≤ 42/10000000 := by
    unfold M center upper b
    linarith
  have hM' : 0 ≤ M := by
    unfold M center upper b
    linarith
  have hV : V ≤ 205/1000000 := by
    unfold V center upper b
    linarith
  have hm := pow_le_pow_left₀ hM' hM 2
  have h₂ := pow_le_pow_left₀ h0.le hu 2
  have h₃ := pow_le_pow_left₀ h0.le hu 3
  have hs := mul_le_mul hM h₂ (sq_nonneg _) (by norm_num)
  have ht := mul_le_mul hV h₂ (sq_nonneg _) (by norm_num)
  have hw := mul_le_mul hm hu h0.le (sq_nonneg _)
  change price4 L M V < _
  rw [show price4 L M V = 10000/3781*L^3 + 300000000/14295961*M*L^2 +
      10000000000000000/358042300357117*(3*V*L^2+6*M^2*L) by
    unfold price4 base center edge upper; ring]
  norm_num
  linarith only [h₃,hs,ht,hw]

private theorem lo : WuChen.b ≤ b := by norm_num [WuChen.b,b]
private theorem hi : b ≤ upper := by norm_num [upper,b]
private theorem pos : 0 < b := by norm_num [b]
private theorem up : upper ≤ 1 := by norm_num [upper]

private def h1 (N : ℕ) : ℝ := ∑ p ∈ primeBlock N b upper, 1/(p:ℝ) * (xp N p-center)
private def h2 (N : ℕ) : ℝ := ∑ p ∈ primeBlock N b upper, 1/(p:ℝ) * (xp N p-center)^2

private theorem first_moment (N : ℕ) :
    h1 N = avg N b upper (fun _ => 1) - center * mass N b upper := by
  rw [h1,avg,mass,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by unfold wp; ring

private theorem second_moment (N : ℕ) :
    h2 N = avg N b upper id - 2*center*avg N b upper (fun _ => 1) + center^2 * mass N b upper := by
  rw [h2,avg,avg,mass,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun p _ => by rw [id_eq]; unfold wp; ring

private theorem avg_const_limit :
    Tendsto (fun N => avg N b upper (fun _ => 1)) atTop (𝓝 (upper-b)) := by
  apply tendsto_of_close
  intro ε hε
  filter_upwards [mass_close hε] with N h
  exact h b upper lo hi

private theorem avg_linear_limit :
    Tendsto (fun N => avg N b upper id) atTop (𝓝 ((upper^2-b^2)/2)) := by
  apply tendsto_of_close
  intro ε hε
  filter_upwards [moment_close 1 hε] with N h
  change |avg N b upper (fun x => x) - (upper^2-b^2)/2| ≤ ε
  have hu := h b upper lo hi up
  norm_num [moment] at hu
  exact hu

private theorem h1_limit :
    Tendsto h1 atTop (𝓝 (upper-b-center*Real.log (upper/b))) := by
  apply (avg_const_limit.sub ((mass_limit pos hi).const_mul center)).congr'
  exact Eventually.of_forall fun N => (first_moment N).symm

private theorem h2_limit :
    Tendsto h2 atTop (𝓝 ((upper^2-b^2)/2-2*center*(upper-b)+center^2*Real.log (upper/b))) := by
  have hs := (avg_linear_limit.sub (avg_const_limit.const_mul (2*center))).add
    ((mass_limit pos hi).const_mul (center^2))
  exact hs.congr' (Eventually.of_forall fun N => (second_moment N).symm)

private def quad (A B C x : ℝ) := A + B*x + C*x^2

private theorem quad_shift (N : ℕ) (A B C w : ℝ) :
    ∑ p ∈ primeBlock N b upper, 1/(p:ℝ)*quad A B C (xp N p-center+w) =
    quad (A*mass N b upper+B*h1 N+C*h2 N) (B*mass N b upper+2*C*h1 N) (C*mass N b upper) w := by
  unfold quad mass h1 h2
  simp only [mul_sum,← sum_add_distrib,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  ring

private def cube (N : ℕ) : ℝ :=
  ∑ x ∈ primeBlock N b upper, 1/(x:ℝ) *
    ∑ y ∈ primeBlock N b upper, 1/(y:ℝ) *
      ∑ z ∈ primeBlock N b upper, 1/(z:ℝ) * poly4 (xp N x) (xp N y) (xp N z)

private theorem quad_three (N : ℕ) (A B C : ℝ) :
    (∑ x ∈ primeBlock N b upper, 1/(x:ℝ) *
      ∑ y ∈ primeBlock N b upper, 1/(y:ℝ) *
        ∑ z ∈ primeBlock N b upper, 1/(z:ℝ) *
          quad A B C (xp N z-center+(xp N y-center+(xp N x-center+0)))) =
    A*(mass N b upper)^3 + 3*B*h1 N*(mass N b upper)^2 +
        C*(3*h2 N*(mass N b upper)^2 + 6*(h1 N)^2*mass N b upper) := by
  simp_rw [quad_shift]
  unfold quad
  ring

private theorem cube_price (N : ℕ) : cube N = price4 (mass N b upper) (h1 N) (h2 N) := by
  refine Eq.trans ?_ ((quad_three N (1/base) (1/base^2) (1/(base^2*edge))).trans ?_)
  · unfold cube
    refine sum_congr rfl fun x _ => congrArg (fun v => 1/(x:ℝ)*v) ?_
    refine sum_congr rfl fun y _ => congrArg (fun v => 1/(y:ℝ)*v) ?_
    refine sum_congr rfl fun z _ => congrArg (fun v => 1/(z:ℝ)*v) ?_
    unfold poly4 quad
    ring
  · unfold price4
    ring

private theorem cube_limit : Tendsto cube atTop (𝓝 limit4) := by
  have hp : Continuous (fun v : ℝ × ℝ × ℝ => price4 v.1 v.2.1 v.2.2) := by
    unfold price4
    fun_prop
  have h := hp.continuousAt.tendsto.comp
    ((mass_limit pos hi).prodMk_nhds (h1_limit.prodMk_nhds h2_limit))
  exact h.congr' (Eventually.of_forall fun N => (cube_price N).symm)

private theorem marked_mem {N : ℕ} (hN : 1 < (N:ℝ)) {v : Fin 4 → ℕ}
    (hv : v ∈ pool 4 3 N) (i : Fin 4) (hi : i.val < 3) :
    v i ∈ primeBlock N b upper := by
  obtain ⟨_,hp,hl,hu⟩ := mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp hv).1 i)
  have hpow := Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num [a,upper] : a < upper)
  exact mem_primeBlock.mpr ⟨hp,hl.le,(hu hi).trans_lt hpow⟩

private theorem last_mem {N : ℕ} {v : Fin 4 → ℕ} (hv : v ∈ pool 4 3 N) :
    (v 3).Prime ∧ v 0*v 1*v 2*v 3 ≤ N := by
  obtain ⟨hw,hp⟩ := mem_filter.mp hv
  refine ⟨(mem_filter.mp (Fintype.mem_piFinset.mp hw 3)).2.1, ?_⟩
  simpa only [Fin.prod_univ_four] using hp

private theorem last_prime {N : ℕ} (hN : 1 < (N:ℝ)) {A : ℝ} (hA : 1 < A)
    (hp : PNT N A) {x y z : ℕ}
    (hx : x ∈ primeBlock N b upper) (hy : y ∈ primeBlock N b upper)
    (hz : z ∈ primeBlock N b upper) (s : Finset (Fin 4 → ℕ))
    (hw : ∀ t ∈ s, (t 3).Prime ∧ x*y*z*t 3 ≤ N)
    (hi : Set.InjOn (fun t : Fin 4 → ℕ => t 3) s) :
    scale N * (s.card:ℝ) ≤ A * (1/(x:ℝ)) * (1/(y:ℝ)) * (1/(z:ℝ)) *
      poly4 (xp N x) (xp N y) (xp N z) := by
  obtain ⟨px,_,hx⟩ := (mem_block hN).mp hx
  obtain ⟨py,_,hy⟩ := (mem_block hN).mp hy
  obtain ⟨pz,_,hz⟩ := (mem_block hN).mp hz
  have hp₀ := Nat.mul_pos (Nat.mul_pos px.pos py.pos) pz.pos
  have ht : s.card ≤ Nat.primeCounting ⌊(N:ℝ)/(x*y*z:ℕ)⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card_of_injOn _ _ hi
    intro t ht
    obtain ⟨htp,htn⟩ := hw t ht
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_,htp⟩
    rw [le_div_iff₀ (by positivity : 0 < ((x*y*z:ℕ):ℝ)),mul_comm]
    exact_mod_cast htn
  let e := 1-xp N x-xp N y-xp N z
  have he : WuChen.b ≤ e := by
    unfold e
    linarith [show WuChen.b+3*upper < 1 by norm_num [upper,WuChen.b]]
  have he₀ := WuChen.Pool.b_pos.trans_le he
  have ht' : xp N (x*y*z)+e ≤ 1 := by
    rw [xp_mul N (Nat.mul_pos px.pos py.pos) pz.pos,xp_mul N px.pos py.pos]
    unfold e
    linarith
  have ha := zero_lt_one.trans hA
  have px' := px.pos
  have py' := py.pos
  have pz' := pz.pos
  calc
    _ ≤ scale N * (Nat.primeCounting ⌊(N:ℝ)/(x*y*z:ℕ)⌋₊ : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (scale_nonneg hN)
    _ ≤ A / ((x*y*z:ℕ)*e) := hp _ hp₀ _ he ht'
    _ = A * (1/(x:ℝ)) * (1/(y:ℝ)) * (1/(z:ℝ)) * (1/e) := by push_cast; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (four_bound hx.le hy.le hz.le) (by positivity)

private theorem count4 {N : ℕ} (hN : 1 < (N:ℝ)) {A : ℝ} (hA : 1 < A) (hp : PNT N A) :
    scale N * ((pool 4 3 N).card:ℝ) ≤ A * cube N := by
  unfold cube
  refine harmonic_fiber (fun v => v 0) (fun _ hv => marked_mem hN hv 0 (by decide)) ?_
  intro p hx
  refine harmonic_fiber (fun v => v 1) ?_ ?_
  · intro v hv
    exact marked_mem hN (mem_filter.mp hv).1 1 (by decide)
  intro q hy
  refine harmonic_fiber (fun v => v 2) ?_ ?_
  · intro v hv
    exact marked_mem hN (mem_filter.mp (mem_filter.mp hv).1).1 2 (by decide)
  intro r hz
  refine last_prime hN hA hp hx hy hz _ ?_ ?_
  · intro v hv
    simp only [mem_filter] at hv
    obtain ⟨⟨⟨hv,rfl⟩,rfl⟩,rfl⟩ := hv
    exact last_mem hv
  · intro v hv w hw he
    simp only [mem_coe,mem_filter] at hv hw
    funext i
    fin_cases i
    · exact hv.1.1.2.trans hw.1.1.2.symm
    · exact hv.1.2.trans hw.1.2.symm
    · exact hv.2.trans hw.2.symm
    · exact he

end Four

theorem pool_four : ∀ᶠ N : ℕ in atTop,
    ((pool 4 3 N).card : ℝ) ≤ 0.15445 * N / Real.log N := by
  have ht := to_card (s := fun N => (pool 4 3 N).card) Four.cube_limit
    (Four.limit4_bound.trans (by norm_num : (0.154279:ℝ) < 0.15445))
    (fun _ hN _ hA hp => Four.count4 hN hA hp)
  filter_upwards [ht] with N h
  rw [mul_div_assoc]
  exact h

end PS
end
