import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPoolMoment
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPoolFinalPrime

/-!
SPDX-License-Identifier: Apache-2.0
Central moments for the three marked prime factors in the four-prime pool.
Original proof by Tazocin with Codex assistance. The logarithm estimates
follow ChenPoolDouble of Goldbach-Proofs (Tazocin, Apache-2.0).
-/
noncomputable section
namespace WuChen.Pool
open Finset

def price4 (L M V : ℝ) : ℝ :=
  L^3/base + 3*M*L^2/base^2 + (3*V*L^2+6*M^2*L)/(base^2*edge)

def limit4 : ℝ :=
  price4 (Real.log (a/b)) (a-b-center*Real.log (a/b))
    ((a^2-b^2)/2-2*center*(a-b)+center^2*Real.log (a/b))

theorem log_bounds :
    47533478/100000000 ≤ Real.log (a/b) ∧ Real.log (a/b) ≤ 47533479/100000000 := by
  have hl := Real.sum_range_le_log_div (x := 185/793) (by norm_num) (by norm_num) 7
  have hu := Real.log_div_le_sum_range_add (x := 185/793) (by norm_num) (by norm_num) 7
  rw [show ((1:ℝ)+185/793)/(1-185/793) = a/b by norm_num [a,b]] at hl hu
  norm_num [Finset.sum_range_succ] at hl hu
  constructor <;> linarith

theorem limit4_bound : limit4 < 6*(43839/1000000) := by
  let L := Real.log (a/b)
  let M := a-b-center*L
  let V := (a^2-b^2)/2-2*center*(a-b)+center^2*L
  obtain ⟨hl,hu⟩ := log_bounds
  have h0 : 0 < L := lt_of_lt_of_le (by norm_num) hl
  have hM : M ≤ -(19028/100000000) := by
    unfold M L
    norm_num [center,a,b] at hl ⊢
    linarith
  have hM' : -(190285/1000000000) ≤ M := by
    unfold M L
    norm_num [center,a,b] at hu ⊢
    linarith
  have hV : V ≤ 337731/1000000000 := by
    unfold V L
    norm_num [center,a,b] at hu ⊢
    linarith
  have hm : M^2 ≤ (190285/1000000000)^2 := by
    rw [← neg_sq M]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h₂ : (47533478/100000000)^2 ≤ L^2 := pow_le_pow_left₀ (by norm_num) hl _
  have h₂' : L^2 ≤ (47533479/100000000)^2 := pow_le_pow_left₀ h0.le hu _
  have h₃ : L^3 ≤ (47533479/100000000)^3 := pow_le_pow_left₀ h0.le hu _
  have hs := mul_le_mul_of_nonneg_right hM (sq_nonneg L)
  have ht := mul_le_mul_of_nonneg_right hV (sq_nonneg L)
  have hw := mul_le_mul hm hu h0.le (sq_nonneg _)
  change price4 L M V < _
  change L ≤ 47533479/100000000 at hu
  change M^2*L ≤ _ at hw
  rw [show price4 L M V = 200/83*L^3 + 120000/6889*M*L^2 +
      80000000/3671837*(3*V*L^2+6*M^2*L) by unfold price4 base center edge a; ring]
  linarith only [h₂,h₂',h₃,hs,ht,hw]

def limitBelt : ℝ :=
  Real.log ((22501/100000)/(209/1000)) * Real.log ((22501/100000)/(216/1000)) *
    Real.log ((23301/100000)/(216/1000)) / (324/1000)

theorem limitBelt_bound : limitBelt < 71/100000 := by
  have hx : Real.log ((22501/100000)/(209/1000)) ≤ 7382/100000 := by
    have hu := Real.log_div_le_sum_range_add (x := 1601/43401) (by norm_num) (by norm_num) 2
    rw [show ((1:ℝ)+1601/43401)/(1-1601/43401) = (22501/100000)/(209/1000)
      by norm_num] at hu
    norm_num [Finset.sum_range_succ] at hu ⊢
    linarith
  have hy : Real.log ((22501/100000)/(216/1000)) ≤ 4087/100000 := by
    have hu := Real.log_div_le_sum_range_add (x := 901/44101) (by norm_num) (by norm_num) 2
    rw [show ((1:ℝ)+901/44101)/(1-901/44101) = (22501/100000)/(216/1000)
      by norm_num] at hu
    norm_num [Finset.sum_range_succ] at hu ⊢
    linarith
  have hz : Real.log ((23301/100000)/(216/1000)) ≤ 7581/100000 := by
    have hu := Real.log_div_le_sum_range_add (x := 1701/44901) (by norm_num) (by norm_num) 2
    rw [show ((1:ℝ)+1701/44901)/(1-1701/44901) = (23301/100000)/(216/1000)
      by norm_num] at hu
    norm_num [Finset.sum_range_succ] at hu ⊢
    linarith
  have hxy := mul_le_mul hx hy (Real.log_nonneg (by norm_num)) (by norm_num)
  have hxyz := mul_le_mul hxy hz (Real.log_nonneg (by norm_num)) (by norm_num)
  exact (div_le_div_of_nonneg_right hxyz (by norm_num : (0:ℝ) ≤ 324/1000)).trans_lt
    (by norm_num)

end WuChen.Pool
end


/-!
SPDX-License-Identifier: Apache-2.0
Exact integration of the symmetric four-prime majorant against discrete
prime reciprocal measures. Original proof by Tazocin with Codex assistance.
The prime harmonic limit is from ChenPrimeHarmonicBlock (Goldbach-Proofs,
Apache-2.0) as modified for the unrestricted complement mass.
-/
noncomputable section
namespace WuChen.Pool
open Filter Finset ChenP3
open scoped Topology

def mass (N : ℕ) (l u : ℝ) : ℝ := ∑ p ∈ primeBlock N l u, 1/(p:ℝ)
def h1 (N : ℕ) : ℝ := ∑ p ∈ primeBlock N b a, 1/(p:ℝ) * (xp N p-center)
def h2 (N : ℕ) : ℝ := ∑ p ∈ primeBlock N b a, 1/(p:ℝ) * (xp N p-center)^2

theorem mass_limit {l u : ℝ} (hl : 0 < l) (hu : l ≤ u) :
    Tendsto (fun N : ℕ => mass N l u) atTop (𝓝 (Real.log (u/l))) :=
  (primeBlock_tendsto hl hu).comp tendsto_natCast_atTop_atTop

private theorem first_moment (N : ℕ) :
    h1 N = avg N b a (fun _ => 1) - center * mass N b a := by
  rw [h1,avg,mass,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by unfold wp; ring

private theorem second_moment (N : ℕ) :
    h2 N = avg N b a id - 2*center*avg N b a (fun _ => 1) + center^2 * mass N b a := by
  rw [h2,avg,avg,mass,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun p _ => by rw [id_eq]; unfold wp; ring

private theorem avg_const_limit :
    Tendsto (fun N => avg N b a (fun _ => 1)) atTop (𝓝 (a-b)) := by
  apply tendsto_of_close
  intro ε hε
  filter_upwards [mass_close hε] with N h
  exact h b a le_rfl b_lt_a.le

private theorem avg_linear_limit :
    Tendsto (fun N => avg N b a id) atTop (𝓝 ((a^2-b^2)/2)) := by
  apply tendsto_of_close
  intro ε hε
  filter_upwards [moment_close 1 hε] with N h
  change |avg N b a (fun x => x) - (a^2-b^2)/2| ≤ ε
  have hu := h b a le_rfl b_lt_a.le a_lt_one.le
  norm_num [moment] at hu
  exact hu

theorem h1_limit :
    Tendsto h1 atTop (𝓝 (a-b-center*Real.log (a/b))) := by
  apply (avg_const_limit.sub ((mass_limit b_pos b_lt_a.le).const_mul center)).congr'
  exact Eventually.of_forall fun N => (first_moment N).symm

theorem h2_limit :
    Tendsto h2 atTop (𝓝 ((a^2-b^2)/2-2*center*(a-b)+center^2*Real.log (a/b))) := by
  have hs := (avg_linear_limit.sub (avg_const_limit.const_mul (2*center))).add
    ((mass_limit b_pos b_lt_a.le).const_mul (center^2))
  exact hs.congr' (Eventually.of_forall fun N => (second_moment N).symm)

private def quad (A B C x : ℝ) := A + B*x + C*x^2

private theorem quad_shift (N : ℕ) (A B C w : ℝ) :
    ∑ p ∈ primeBlock N b a, 1/(p:ℝ)*quad A B C (xp N p-center+w) =
    quad (A*mass N b a+B*h1 N+C*h2 N) (B*mass N b a+2*C*h1 N) (C*mass N b a) w := by
  unfold quad mass h1 h2
  simp only [mul_sum,← sum_add_distrib,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  ring

def cube (N : ℕ) : ℝ :=
  ∑ x ∈ primeBlock N b a, 1/(x:ℝ) *
    ∑ y ∈ primeBlock N b a, 1/(y:ℝ) *
      ∑ z ∈ primeBlock N b a, 1/(z:ℝ) * poly4 (xp N x) (xp N y) (xp N z)

private theorem quad_three (N : ℕ) (A B C : ℝ) :
    (∑ x ∈ primeBlock N b a, 1/(x:ℝ) *
      ∑ y ∈ primeBlock N b a, 1/(y:ℝ) *
        ∑ z ∈ primeBlock N b a, 1/(z:ℝ) *
          quad A B C (xp N z-center+(xp N y-center+(xp N x-center+0)))) =
    A*(mass N b a)^3 + 3*B*h1 N*(mass N b a)^2 +
        C*(3*h2 N*(mass N b a)^2 + 6*(h1 N)^2*mass N b a) := by
  simp_rw [quad_shift]
  unfold quad
  ring

theorem cube_price (N : ℕ) : cube N = price4 (mass N b a) (h1 N) (h2 N) := by
  refine Eq.trans ?_ ((quad_three N (1/base) (1/base^2) (1/(base^2*edge))).trans ?_)
  · unfold cube
    refine sum_congr rfl fun x _ => congrArg (fun v => 1/(x:ℝ)*v) ?_
    refine sum_congr rfl fun y _ => congrArg (fun v => 1/(y:ℝ)*v) ?_
    refine sum_congr rfl fun z _ => congrArg (fun v => 1/(z:ℝ)*v) ?_
    unfold poly4 quad
    ring
  · unfold price4
    ring

theorem cube_limit : Tendsto cube atTop (𝓝 limit4) := by
  have hp : Continuous (fun v : ℝ × ℝ × ℝ => price4 v.1 v.2.1 v.2.2) := by
    unfold price4
    fun_prop
  have h := hp.continuousAt.tendsto.comp
    ((mass_limit b_pos b_lt_a.le).prodMk_nhds (h1_limit.prodMk_nhds h2_limit))
  exact h.congr' (Eventually.of_forall fun N => (cube_price N).symm)

def stripMass (N : ℕ) : ℝ :=
  mass N (209/1000) (22501/100000) * mass N (216/1000) (22501/100000) *
    mass N (216/1000) (23301/100000) / (324/1000)

theorem strip_limit : Tendsto stripMass atTop (𝓝 limitBelt) := by
  have hx := mass_limit (l := 209/1000) (u := 22501/100000) (by norm_num) (by norm_num)
  have hy := mass_limit (l := 216/1000) (u := 22501/100000) (by norm_num) (by norm_num)
  have hz := mass_limit (l := 216/1000) (u := 23301/100000) (by norm_num) (by norm_num)
  exact ((hx.mul hy).mul hz).div_const _

end WuChen.Pool
end

/-!
SPDX-License-Identifier: Apache-2.0
Permuting the three strictly ordered marks in the four-prime pool
and bounding the narrow transition strip.
Original proof by Tazocin with Codex assistance.
-/
noncomputable section
namespace WuChen.Pool
open Filter Finset ChenP3
open scoped Topology Classical

private theorem last_four {N : ℕ} (hN : 1 < (N:ℝ)) {A : ℝ} (hA : 1 < A)
    (hp : PNT N A) {α : Type} (s : Finset α) (w : α → ℕ)
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {F : ℝ} (hF : 0 ≤ F)
    (hcost : ∀ t ∈ s, ∃ e : ℝ, b ≤ e ∧ xp N (x*y*z)+e ≤ 1 ∧ 1/e ≤ F)
    (hw : ∀ t ∈ s, (w t).Prime ∧ x*y*z*w t < N)
    (hi : Set.InjOn w s) :
    scale N * (s.card:ℝ) ≤ A * (1/(x:ℝ)) * (1/(y:ℝ)) * (1/(z:ℝ)) * F := by
  have hA₀ := zero_lt_one.trans hA
  rcases s.eq_empty_or_nonempty with rfl|⟨t,ht⟩
  · rw [card_empty,Nat.cast_zero,mul_zero]
    positivity
  obtain ⟨e,he,hp',hc⟩ := hcost t ht
  have he₀ := b_pos.trans_le he
  refine (hp.count hN s w (by positivity) he hp' hw hi).trans ?_
  calc
    _ = A * (1/(x:ℝ)) * (1/(y:ℝ)) * (1/(z:ℝ)) * (1/e) := by push_cast; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

private theorem quad_family {N : ℕ} (hN : 1 < (N:ℝ)) {A : ℝ} (hA : 1 < A)
    (hp : PNT N A) {α : Type} {s : Finset α} (x y z w : α → ℕ)
    {l₁ l₂ l₃ u₁ u₂ u₃ : ℝ} {F : ℕ → ℕ → ℕ → ℝ}
    (hm : ∀ t ∈ s, x t ∈ primeBlock N l₁ u₁ ∧ y t ∈ primeBlock N l₂ u₂ ∧
      z t ∈ primeBlock N l₃ u₃)
    (hw : ∀ t ∈ s, (w t).Prime ∧ x t*y t*z t*w t < N)
    (hi : ∀ t ∈ s, ∀ q ∈ s, x t = x q → y t = y q → z t = z q → w t = w q → t = q)
    (hF : ∀ p ∈ primeBlock N l₁ u₁, ∀ q ∈ primeBlock N l₂ u₂,
      ∀ r ∈ primeBlock N l₃ u₃, 0 ≤ F p q r)
    (hc : ∀ t ∈ s, ∃ e : ℝ, b ≤ e ∧ xp N (x t*y t*z t)+e ≤ 1 ∧
      1/e ≤ F (x t) (y t) (z t)) :
    scale N * (s.card:ℝ) ≤ A *
      ∑ p ∈ primeBlock N l₁ u₁, 1/(p:ℝ) *
        ∑ q ∈ primeBlock N l₂ u₂, 1/(q:ℝ) *
          ∑ r ∈ primeBlock N l₃ u₃, 1/(r:ℝ) * F p q r := by
  refine harmonic_fiber x (fun t ht => (hm t ht).1) ?_
  intro p h₁
  refine harmonic_fiber y ?_ ?_
  · intro t ht
    exact (hm t (mem_filter.mp ht).1).2.1
  intro q h₂
  refine harmonic_fiber z ?_ ?_
  · intro t ht
    exact (hm t (mem_filter.mp (mem_filter.mp ht).1).1).2.2
  intro r h₃
  refine last_four hN hA hp _ w (mem_primeBlock.mp h₁).1.pos (mem_primeBlock.mp h₂).1.pos
    (mem_primeBlock.mp h₃).1.pos (hF _ h₁ _ h₂ _ h₃) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter] at ht
    obtain ⟨⟨⟨ht,rfl⟩,rfl⟩,rfl⟩ := ht
    exact hc t ht
  · intro t ht
    simp only [mem_filter] at ht
    obtain ⟨⟨⟨ht,rfl⟩,rfl⟩,rfl⟩ := ht
    exact hw t ht
  · intro t ht u hu h
    simp only [mem_coe,mem_filter] at ht hu
    exact hi _ ht.1.1.1 _ hu.1.1.1 (ht.1.1.2.trans hu.1.1.2.symm)
      (ht.1.2.trans hu.1.2.symm) (ht.2.trans hu.2.symm) h

private abbrev Tag := Equiv.Perm (Fin 3) × Family 1
private def tags (N : ℕ) : Finset Tag := univ ×ˢ pool 1 N
private def marks (s : Family 1) : Fin 3 → ℕ := ![s.1,s.2.1,s.2.2.1]
private def slot (i : Fin 3) (t : Tag) := marks t.2 (t.1 i)
private def lastMark (t : Tag) := t.2.2.2.2 0

private theorem increasing {N : ℕ} {s : Family 1} (hs : s ∈ pool 1 N) :
    StrictMono (marks s) := by
  obtain ⟨_,_,_,_,_,hx,hy,_⟩ := mem_filter.mp hs
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact hx
  · exact hy

private theorem tag_inj (N : ℕ) :
    ∀ t ∈ tags N, ∀ u ∈ tags N, slot 0 t = slot 0 u → slot 1 t = slot 1 u →
      slot 2 t = slot 2 u → lastMark t = lastMark u → t = u := by
  rintro ⟨σ,s⟩ hs ⟨τ,t⟩ ht h₀ h₁ h₂ he
  have hs' := increasing (mem_product.mp hs).2
  have ht' := increasing (mem_product.mp ht).2
  have hall : ∀ i, marks s (σ i) = marks t (τ i) := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  have hm : ∀ i, marks s i = marks t (τ (σ.symm i)) := by
    intro i
    simpa only [Equiv.apply_symm_apply] using hall (σ.symm i)
  have hmono : StrictMono (fun i => τ (σ.symm i)) := by
    intro i j hij
    apply ht'.lt_iff_lt.mp
    rw [← hm,← hm]
    exact hs' hij
  have hp : σ = τ := by
    apply Equiv.ext
    intro i
    simpa only [Equiv.symm_apply_apply] using (hmono.apply_eq (x := σ i)).symm
  have hf : marks s = marks t := by
    ext i
    simpa only [hp,Equiv.apply_symm_apply] using hm i
  refine Prod.ext hp ?_
  rcases s with ⟨x,y,z,w⟩
  rcases t with ⟨x',y',z',w'⟩
  simp only [Prod.mk.injEq]
  refine ⟨congrFun hf 0,congrFun hf 1,congrFun hf 2,?_⟩
  funext i
  fin_cases i
  exact he

private theorem tag_mem {N : ℕ} {t : Tag} (ht : t ∈ tags N) (i : Fin 3) :
    slot i t ∈ primeBlock N b a := by
  obtain ⟨_,px,py,pz,hx,hxy,hyz,hz,_⟩ := mem_filter.mp (mem_product.mp ht).2
  have h₁ : (N:ℝ)^b ≤ t.2.2.1 := hx.trans (by exact_mod_cast hxy.le)
  have h₂ : (t.2.2.1:ℝ) < (N:ℝ)^a := lt_trans (by exact_mod_cast hyz) hz
  have hh : ∀ j, marks t.2 j ∈ primeBlock N b a := by
    intro j
    fin_cases j
    · exact mem_primeBlock.mpr ⟨px,hx,lt_trans (by exact_mod_cast hxy) h₂⟩
    · exact mem_primeBlock.mpr ⟨py,h₁,h₂⟩
    · exact mem_primeBlock.mpr ⟨pz,h₁.trans (by exact_mod_cast hyz.le),hz⟩
  exact hh (t.1 i)

private theorem tag_prod {N : ℕ} {t : Tag} (ht : t ∈ tags N) :
    (lastMark t).Prime ∧ slot 0 t * slot 1 t * slot 2 t * lastMark t < N := by
  obtain ⟨_,_,_,_,_,_,_,_,hw,hp⟩ := mem_filter.mp (mem_product.mp ht).2
  have hs : slot 0 t * slot 1 t * slot 2 t = t.2.1*t.2.2.1*t.2.2.2.1 := by
    simpa only [Fin.prod_univ_three] using! Equiv.prod_comp t.1 (marks t.2)
  rw [hs]
  exact ⟨(hw 0).1,by simpa only [Fin.prod_univ_one,lastMark] using hp⟩

private theorem four_data {N : ℕ} (hN : 1 < (N:ℝ)) {x y z : ℕ}
    (hx : x ∈ primeBlock N b a) (hy : y ∈ primeBlock N b a) (hz : z ∈ primeBlock N b a) :
    0 ≤ poly4 (xp N x) (xp N y) (xp N z) ∧
      ∃ e : ℝ, b ≤ e ∧ xp N (x*y*z)+e ≤ 1 ∧ 1/e ≤ poly4 (xp N x) (xp N y) (xp N z) := by
  obtain ⟨px,_,hx⟩ := (mem_block hN).mp hx
  obtain ⟨py,_,hy⟩ := (mem_block hN).mp hy
  obtain ⟨pz,_,hz⟩ := (mem_block hN).mp hz
  have he : b ≤ 1-xp N x-xp N y-xp N z := by
    linarith [show b+3*a < 1 by norm_num [a,b]]
  have he' := b_pos.trans_le he
  have h := four_bound hx.le hy.le hz.le
  refine ⟨le_trans (by positivity) h,_,he,?_,h⟩
  rw [xp_mul N (Nat.mul_pos px.pos py.pos) pz.pos,xp_mul N px.pos py.pos]
  linarith

private theorem count4 {N : ℕ} (hN : 1 < (N:ℝ)) {A : ℝ} (hA : 1 < A) (hp : PNT N A) :
    scale N * ((tags N).card:ℝ) ≤ A * cube N := by
  unfold cube
  refine quad_family hN hA hp (slot 0) (slot 1) (slot 2) lastMark
    (F := fun p q r => poly4 (xp N p) (xp N q) (xp N r))
    (fun _ ht => ⟨tag_mem ht 0,tag_mem ht 1,tag_mem ht 2⟩)
    (fun _ ht => tag_prod ht) (tag_inj N) ?_ ?_
  · exact fun _ hx _ hy _ hz => (four_data hN hx hy hz).1
  · exact fun _ ht => (four_data hN (tag_mem ht 0) (tag_mem ht 1) (tag_mem ht 2)).2

theorem pool_one : ∀ᶠ N : ℕ in atTop,
    ((pool 1 N).card:ℝ) ≤ 43839/1000000 * ((N:ℝ)/Real.log N) := by
  have hs := to_card (s := fun N => (tags N).card) cube_limit limit4_bound
    (fun _ hN _ hA hp => count4 hN hA hp)
  filter_upwards [hs] with N h
  simp only [tags,card_product,card_univ,Fintype.card_perm,Fintype.card_fin,
    show Nat.factorial 3 = 6 by decide,Nat.cast_mul,Nat.cast_ofNat] at h
  linarith

private theorem strip_sum (N : ℕ) :
    stripMass N =
      ∑ x ∈ primeBlock N (209/1000) (22501/100000), 1/(x:ℝ) *
        ∑ y ∈ primeBlock N (216/1000) (22501/100000), 1/(y:ℝ) *
          ∑ z ∈ primeBlock N (216/1000) (23301/100000), 1/(z:ℝ) * (1/(324/1000)) := by
  have hs (s : Finset ℕ) (D : ℝ) :
      (∑ p ∈ s, 1/(p:ℝ)*D) = (∑ p ∈ s, 1/(p:ℝ))*D := (sum_mul _ _ _).symm
  simp_rw [hs]
  unfold stripMass mass
  ring

private theorem strip_mem {N : ℕ} (hN : 1 < (N:ℝ)) {t : Family 1} (ht : t ∈ narrow N) :
    t.1 ∈ primeBlock N (209/1000) (22501/100000) ∧
    t.2.1 ∈ primeBlock N (216/1000) (22501/100000) ∧
    t.2.2.1 ∈ primeBlock N (216/1000) (23301/100000) := by
  obtain ⟨ht,hx,hx',hy,hy',hz,hz',_⟩ := mem_filter.mp ht
  obtain ⟨_,px,py,pz,_⟩ := mem_filter.mp ht
  have h₁ := Real.rpow_lt_rpow_of_exponent_lt hN
    (by norm_num : (225:ℝ)/1000 < 22501/100000)
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hN
    (by norm_num : (233:ℝ)/1000 < 23301/100000)
  exact ⟨mem_primeBlock.mpr ⟨px,hx,hx'.trans_lt h₁⟩,
    mem_primeBlock.mpr ⟨py,hy,hy'.trans_lt h₁⟩,mem_primeBlock.mpr ⟨pz,hz,hz'.trans_lt h₂⟩⟩

private theorem strip_cost {N : ℕ} (hN : 1 < (N:ℝ)) {t : Family 1} (ht : t ∈ narrow N) :
    xp N (t.1*t.2.1*t.2.2.1)+324/1000 ≤ 1 := by
  obtain ⟨ht,_,_,_,_,_,_,hm⟩ := mem_filter.mp ht
  obtain ⟨_,px,py,pz,_⟩ := mem_filter.mp ht
  have hp := Nat.mul_pos (Nat.mul_pos px.pos py.pos) pz.pos
  have hl := Real.log_le_log (by positivity) hm
  rw [Real.log_rpow (zero_lt_one.trans hN)] at hl
  have hu : xp N (t.1*t.2.1*t.2.2.1) ≤ 676/1000 :=
    (div_le_iff₀ (Real.log_pos hN)).mpr hl
  linarith

private theorem strip_count {N : ℕ} (hN : 1 < (N:ℝ)) {A : ℝ} (hA : 1 < A) (hp : PNT N A) :
    scale N * ((narrow N).card:ℝ) ≤ A * stripMass N := by
  rw [strip_sum]
  refine quad_family hN hA hp (s := narrow N) (fun t => t.1) (fun t => t.2.1)
    (fun t => t.2.2.1) (fun t => t.2.2.2 0) (F := fun _ _ _ => 1/(324/1000))
    (fun _ ht => strip_mem hN ht) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨_,_,_,_,_,_,_,_,hw,hm⟩ := mem_filter.mp (mem_filter.mp ht).1
    exact ⟨(hw 0).1,by simpa only [Fin.prod_univ_one] using hm⟩
  · rintro ⟨x,y,z,w⟩ _ ⟨x',y',z',w'⟩ _ hx hy hz hw
    simp only [Prod.mk.injEq]
    refine ⟨hx,hy,hz,?_⟩
    funext i
    fin_cases i
    exact hw
  · exact fun _ _ _ _ _ _ => by norm_num
  · exact fun _ ht => ⟨324/1000,by norm_num [b],strip_cost hN ht,le_rfl⟩

theorem pool_narrow : ∀ᶠ N : ℕ in atTop,
    ((narrow N).card:ℝ) ≤ 71/100000 * ((N:ℝ)/Real.log N) := by
  exact to_card strip_limit limitBelt_bound (fun _ hN _ hA hp => strip_count hN hA hp)

end WuChen.Pool
end
