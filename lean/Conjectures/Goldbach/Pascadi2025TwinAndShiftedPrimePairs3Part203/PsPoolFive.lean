import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCount
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPoolMoment
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPoolFinalPrime

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Tazocin,
SynthLichtman2023TwfGoldbachUpperBound33907.WuPoolScalar, WuPoolLayers,
WuPoolMany and WuPoolFinalPrime, revision 179912877bbcea1146409ff2eb00f3fa9d2e7521.
We count ordered five-tuples over the full simplex, with a closed upper product
endpoint and the common lower exponent of the shifted-prime sieve.
-/

noncomputable section
namespace PS
open Filter Finset ChenP3 WuChen.Pool
open scoped Classical Topology

namespace Five

private def price : ℝ := 1 / (b^4 * (1 - 4*b))
private def width : ℝ := 1 - 5*b

private theorem low : WuChen.b ≤ b := by norm_num [b,WuChen.b]
private theorem pos : 0 < b := b_pos.trans_le low
private theorem width_nonneg : 0 ≤ width := by norm_num [width,b]

/-- Four applications of the prime average use up the excess exponent t. -/
private def pile (N : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => price
  | n+1, t => avg N b (b+t) (fun x => pile N n (b+t-x))

private def Close (n : ℕ) (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ width →
    |pile N n t - g t| ≤ ε

private theorem step {n d : ℕ} {g G : ℝ → ℝ} (hg : Close n g)
    (c : ℝ → Fin d → ℝ) (hc : ∀ i, Continuous (fun t => c t i))
    (he : ∀ t x, g (b+t-x) = evalP (c t) x)
    (hi : ∀ t, G t = integP (c t) b (b+t)) : Close (n+1) G := by
  intro ε hε
  obtain ⟨C,hC,hc'⟩ := coeff_bound (fun t _ _ _ => c t)
    (fun i => (hc i).comp continuous_fst)
  filter_upwards [bind_close d hC hε, hg (ε/4) (by positivity)] with N h hprev t ht hu
  have hbt : b + t ≤ 1 := by unfold width at hu; linarith [pos]
  have hsum := hc' t 0 0 0 ht (by linarith [pos]) le_rfl zero_le_one
    le_rfl zero_le_one le_rfl zero_le_one
  rw [pile]
  refine h b (b+t) low (by linarith) hbt (c t) hsum _
    (fun x => g (b+t-x)) _ (he t) (hi t) ?_
  intro x hl hr
  exact hprev (b+t-x) (by linarith) (by linarith)

private theorem close_zero : Close 0 (fun _ => price) := by
  intro ε hε
  exact Eventually.of_forall fun N t _ _ => by simp [pile,hε.le]

private theorem close_one : Close 1 (fun t => price*t) := by
  refine step close_zero (d := 1) (fun _ => ![price]) ?_ ?_ ?_
  · intro i; exact continuous_const
  · intro t x; simp [evalP]
  · intro t; norm_num [integP,moment]

private theorem close_two : Close 2 (fun t => price*t^2/2) := by
  refine step close_one (d := 2) (fun t => ![price*(b+t),-price]) ?_ ?_ ?_
  · intro i; fin_cases i <;> simp <;> fun_prop
  · intro t x; norm_num [evalP,Fin.sum_univ_succ]; ring
  · intro t; norm_num [integP,moment,Fin.sum_univ_succ]; ring

private theorem close_three : Close 3 (fun t => price*t^3/6) := by
  refine step close_two (d := 3)
    (fun t => ![price*(b+t)^2/2,-price*(b+t),price/2]) ?_ ?_ ?_
  · intro i; fin_cases i <;> simp <;> fun_prop
  · intro t x; norm_num [evalP,Fin.sum_univ_succ]; ring
  · intro t; norm_num [integP,moment,Fin.sum_univ_succ]; ring

private theorem close_four : Close 4 (fun t => price*t^4/24) := by
  refine step close_three (d := 4)
    (fun t => ![price*(b+t)^3/6,-price*(b+t)^2/2,price*(b+t)/2,-price/6]) ?_ ?_ ?_
  · intro i; fin_cases i <;> simp <;> fun_prop
  · intro t x; norm_num [evalP,Fin.sum_univ_succ]; ring
  · intro t; norm_num [integP,moment,Fin.sum_univ_succ]; ring

private theorem limit : Tendsto (fun N => pile N 4 width) atTop (𝓝 (price*width^4/24)) := by
  apply tendsto_of_close
  intro ε hε
  filter_upwards [close_four ε hε] with N h
  exact h width width_nonneg le_rfl

private theorem limit_lt : price*width^4/24 < 0.082 := by
  norm_num [price,width,b]

private theorem combine {x y : ℝ} (hx : b ≤ x) (hy : b ≤ y) :
    b*(x+y-b) ≤ x*y := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

private theorem five_bound {x y z t : ℝ} (hx : b ≤ x) (hy : b ≤ y) (hz : b ≤ z)
    (ht : b ≤ t) (he : b ≤ 1-x-y-z-t) :
    1/(x*y*z*t*(1-x-y-z-t)) ≤ price := by
  let e := 1-x-y-z-t
  have hb := pos
  have hz' := hb.trans_le hz
  have ht' := hb.trans_le ht
  have he' : 0 < e := hb.trans_le he
  apply one_div_le_one_div_of_le (by norm_num [b] : 0 < b^4*(1-4*b))
  have h₁ := combine hx hy
  have h₂ := combine (x:=x+y-b) (by linarith) hz
  have h₃ := combine (x:=x+y-b+z-b) (by linarith) ht
  have h₄ := combine (x:=x+y-b+z-b+t-b) (by linarith) he
  calc
    _ = b^3*(b*(x+y-b+z-b+t-b+e-b)) := by unfold e; ring
    _ ≤ b^3*((x+y-b+z-b+t-b)*e) := mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = b^2*(b*(x+y-b+z-b+t-b))*e := by ring
    _ ≤ b^2*((x+y-b+z-b)*t)*e := by gcongr
    _ = b*(b*(x+y-b+z-b))*t*e := by ring
    _ ≤ b*((x+y-b)*z)*t*e := by gcongr
    _ = b*(x+y-b)*z*t*e := by ring
    _ ≤ x*y*z*t*e := by gcongr

private theorem weight {N : ℕ} {A : ℝ} (hA : 1 < A) {x y z t : ℕ}
    (px : 0 < x) (py : 0 < y) (pz : 0 < z) (pt : 0 < t)
    (hx : b ≤ xp N x) (hy : b ≤ xp N y) (hz : b ≤ xp N z) (ht : b ≤ xp N t)
    (he : b ≤ 1-xp N x-xp N y-xp N z-xp N t) :
    A / (↑(x*y*z*t)*(1-xp N x-xp N y-xp N z-xp N t)) ≤
      A*wp N x*wp N y*wp N z*wp N t*
        price := by
  have hA₀ := zero_lt_one.trans hA
  have hx₀ := pos.trans_le hx
  have hy₀ := pos.trans_le hy
  have hz₀ := pos.trans_le hz
  have ht₀ := pos.trans_le ht
  have he₀ := pos.trans_le he
  calc
    _ = A*wp N x*wp N y*wp N z*wp N t*
        (1/(xp N x*xp N y*xp N z*xp N t*(1-xp N x-xp N y-xp N z-xp N t))) := by
      unfold wp
      push_cast
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (five_bound hx hy hz ht he) (by unfold wp; positivity)

private abbrev Tuple := Fin 5 → ℕ

private theorem prime {N : ℕ} {s : Tuple} (hs : s ∈ pool 5 0 N) (i : Fin 5) :
    (s i).Prime ∧ (N:ℝ)^b < s i := by
  have h := (mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp hs).1 i)).2
  exact ⟨h.1,h.2.1⟩

private theorem product {N : ℕ} {s : Tuple} (hs : s ∈ pool 5 0 N) :
    s 0 * s 1 * s 2 * s 3 * s 4 ≤ N := by
  simpa [Fin.prod_univ_succ,mul_assoc] using (mem_filter.mp hs).2

private theorem coord {N : ℕ} (hN : 1 < (N:ℝ)) {s : Tuple} (hs : s ∈ pool 5 0 N) (i : Fin 5) :
    b < xp N (s i) := by
  have hp := (prime hs i).1.pos
  rw [xp,lt_div_iff₀ (Real.log_pos hN),← Real.log_rpow (zero_lt_one.trans hN),
    Real.log_lt_log_iff (by positivity) (by positivity)]
  exact (prime hs i).2

private theorem blocks {N : ℕ} (hN : 1 < (N:ℝ)) {s : Tuple} (hs : s ∈ pool 5 0 N) :
    s 0 ∈ primeBlock N b (b+width) ∧
    s 1 ∈ primeBlock N b (b+(b+width-xp N (s 0))) ∧
    s 2 ∈ primeBlock N b (b+(b+(b+width-xp N (s 0))-xp N (s 1))) ∧
    s 3 ∈ primeBlock N b (b+(b+(b+(b+width-xp N (s 0))-xp N (s 1))-xp N (s 2))) := by
  have h₀ := (prime hs 0).1.pos
  have h₁ := (prime hs 1).1.pos
  have h₂ := (prime hs 2).1.pos
  have h₃ := (prime hs 3).1.pos
  have h₄ := (prime hs 4).1.pos
  have ht : xp N (s 0*s 1*s 2*s 3*s 4) ≤ xp N N :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (by exact_mod_cast product hs)) (Real.log_pos hN).le
  rw [xp_self hN,
    xp_mul N (x:=s 0*s 1*s 2*s 3) (y:=s 4) (by positivity) h₄,
    xp_mul N (x:=s 0*s 1*s 2) (y:=s 3) (by positivity) h₃,
    xp_mul N (x:=s 0*s 1) (y:=s 2) (by positivity) h₂,
    xp_mul N h₀ h₁] at ht
  unfold width
  refine ⟨(mem_block hN).mpr ⟨(prime hs 0).1,(coord hN hs 0).le,?_⟩,
    (mem_block hN).mpr ⟨(prime hs 1).1,(coord hN hs 1).le,?_⟩,
    (mem_block hN).mpr ⟨(prime hs 2).1,(coord hN hs 2).le,?_⟩,
    (mem_block hN).mpr ⟨(prime hs 3).1,(coord hN hs 3).le,?_⟩⟩
  all_goals linarith only [ht,coord hN hs 1,coord hN hs 2,coord hN hs 3,coord hN hs 4]

private theorem count_closed {N : ℕ} {A : ℝ} (h : PNT N A) (hN : 1 < (N:ℝ))
    {α : Type} (s : Finset α) (f : α → ℕ)
    {P : ℕ} (hP : 0 < P) {e : ℝ} (he : b ≤ e) (hp : xp N P + e ≤ 1)
    (hf : ∀ t ∈ s, (f t).Prime ∧ P*f t ≤ N) (hi : Set.InjOn f s) :
    scale N * (s.card:ℝ) ≤ A / (P*e) := by
  have hs : s.card ≤ Nat.primeCounting ⌊(N:ℝ)/P⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card_of_injOn f _ hi
    intro t ht
    obtain ⟨htp,htn⟩ := hf t ht
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_,htp⟩
    rw [le_div_iff₀ (by positivity : 0 < (P:ℝ)),mul_comm]
    exact_mod_cast htn
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (scale_nonneg hN)).trans
    (h P hP e (low.trans he) hp)

set_option maxHeartbeats 800000 in
private theorem count {N : ℕ} (hN : 1 < (N:ℝ)) {A : ℝ} (hA : 1 < A) (hp : PNT N A) :
    scale N * ((pool 5 0 N).card:ℝ) ≤ A * pile N 4 width := by
  rw [pile]
  refine avg_fiber hN (fun s : Tuple => s 0) ?_ ?_
  · intro s hs
    exact (blocks hN hs).1
  intro x px hx hx'
  have hx₀ := px.pos
  rw [pile]
  refine avg_fiber hN (fun s : Tuple => s 1) ?_ ?_
  · intro s hs
    simp only [mem_filter] at hs
    obtain ⟨hs,rfl⟩ := hs
    exact (blocks hN hs).2.1
  intro y py hy hy'
  have hy₀ := py.pos
  rw [pile]
  refine avg_fiber hN (fun s : Tuple => s 2) ?_ ?_
  · intro s hs
    simp only [mem_filter] at hs
    obtain ⟨⟨hs,rfl⟩,rfl⟩ := hs
    exact (blocks hN hs).2.2.1
  intro z pz hz hz'
  have hz₀ := pz.pos
  rw [pile]
  refine avg_fiber hN (fun s : Tuple => s 3) ?_ ?_
  · intro s hs
    simp only [mem_filter] at hs
    obtain ⟨⟨⟨hs,rfl⟩,rfl⟩,rfl⟩ := hs
    exact (blocks hN hs).2.2.2
  intro t pt ht ht'
  have ht₀ := pt.pos
  have he : b ≤ 1-xp N x-xp N y-xp N z-xp N t := by
    unfold width at ht'
    linarith only [ht']
  have hm : xp N (x*y*z*t) + (1-xp N x-xp N y-xp N z-xp N t) ≤ 1 := by
    rw [xp_mul N (x := x*y*z) (y := t) (by positivity) ht₀,
      xp_mul N (x := x*y) (y := z) (by positivity) hz₀, xp_mul N hx₀ hy₀]
    linarith
  refine (count_closed hp hN _ (fun s : Tuple => s 4) (by positivity) he hm ?_ ?_).trans ?_
  · intro s hs
    simp only [mem_filter] at hs
    obtain ⟨⟨⟨⟨hs,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hs
    exact ⟨(prime hs 4).1,product hs⟩
  · intro s hs q hq heq
    simp only [Finset.mem_coe,mem_filter] at hs hq
    funext i
    fin_cases i
    · exact hs.1.1.1.2.trans hq.1.1.1.2.symm
    · exact hs.1.1.2.trans hq.1.1.2.symm
    · exact hs.1.2.trans hq.1.2.symm
    · exact hs.2.trans hq.2.symm
    · exact heq
  · exact weight hA hx₀ hy₀ hz₀ ht₀ hx hy hz ht he

end Five

theorem pool_five : ∀ᶠ N : ℕ in atTop,
    ((pool 5 0 N).card : ℝ) ≤ 0.082 * N / Real.log N := by
  simp only [mul_div_assoc]
  refine to_card Five.limit Five.limit_lt ?_
  intro N hN A hA hp
  exact Five.count hN hA hp

end PS
end
