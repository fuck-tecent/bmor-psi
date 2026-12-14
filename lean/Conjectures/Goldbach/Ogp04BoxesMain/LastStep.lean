import Conjectures.Goldbach.Ogp04BoxesMain.SparseLattice

/- Period -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

open scoped ComplexConjugate

def radStep (n j : ℕ) := 4*π*(j:ℝ)/(dim (2*n):ℝ)
def sectionX (P : ℝ) (n j : ℕ) := 2*P*exp (radStep n j)
def capX (P : ℝ) := 2*P*exp (4*π)

lemma sect_rng {P : ℝ} (hp : 0 < P) {n j : ℕ} (hj : j ∈ range (dim (2*n))) :
    2*P ≤ sectionX P n j ∧ sectionX P n j ≤ capX P := by
  have hd : 0 < (dim (2*n):ℝ) := Nat.cast_pos.mpr (dim_pos _)
  have hu : radStep n j ≤ 4*π := by
    rw [radStep,div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hj).le) (by positivity)
  exact ⟨le_mul_of_one_le_right (by positivity) (one_le_exp (by unfold radStep; positivity)),
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) (by positivity)⟩

lemma rot_node (n j : ℕ) (m : ℤ) :
    rot (m/2*radStep n j) = node (2*n) j ^ m := by
  rw [rot,node,root,← Complex.exp_nat_mul,← Complex.exp_int_mul]
  congr 1
  unfold radStep
  push_cast
  ring

lemma rad_ortho {n : ℕ} {k l : G} (hk : k ∈ rect n) (hl : l ∈ rect n) (hne : k.im ≠ l.im) :
    ∑ j ∈ range (dim (2*n)), node (2*n) j ^ (k.im-l.im) = 0 := by
  have ha := (rect_mem.mp hk).2
  have hb := (rect_mem.mp hl).2
  simp only [modes,mem_Icc] at ha hb
  let u := (k.im+4*n).toNat
  let v := (l.im+4*n).toNat
  have hu : u < dim (2*n) := by unfold u dim; omega
  have hv : v < dim (2*n) := by unfold v dim; omega
  have hd : k.im-l.im = (u:ℤ) - v := by unfold u v; omega
  have he : u ≠ v := by omega
  have h := ortho (2*n) u v hu hv
  rw [ite_eq_right he] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun j _ => ?_
  rw [hd,zpow_sub₀ (node_ne _ _),zpow_natCast,zpow_natCast,div_eq_mul_inv,
    Complex.inv_eq_conj (by simp [norm_pow,node_unit])]

def trend (k : G) (x : ℝ) := rot ((k.im:ℝ)/2 * log x)

lemma period_zero {n : ℕ} {k l : G} (hk : k ∈ rect n) (hl : l ∈ rect n) (hne : k ≠ l)
    {P : ℝ} (hp : 0 < P) {c : ℂ} (hc : (k-l).re ≠ 0 → c = 0) :
    ∑ j ∈ range (dim (2*n)), c * trend (k-l) (sectionX P n j) = 0 := by
  by_cases hr : (k-l).re = 0
  · have hi : k.im ≠ l.im := by
      intro he
      apply hne
      ext
      · change k.re-l.re = 0 at hr
        exact sub_eq_zero.mp hr
      · exact he
    have hh (j : ℕ) : trend (k-l) (sectionX P n j) =
        trend (k-l) (2*P) * node (2*n) j ^ (k.im-l.im) := by
      rw [← rot_node,trend,trend,sectionX,log_mul (by positivity) (by positivity),log_exp,mul_add]
      change rot (((↑(k.im-l.im):ℝ)/2)*log (2*P) + _) = _
      unfold rot
      rw [Complex.ofReal_add,add_mul,Complex.exp_add]
      rfl
    simp_rw [hh]
    rw [← mul_sum,← mul_sum,rad_ortho hk hl hi,mul_zero,mul_zero]
  · simp [hc hr]

def primesTo (x : ℝ) := gPrimaryPrimes ⌊x⌋₊
lemma primesTo_mem {x : ℝ} (hx : 0 ≤ x) {p : G} :
    p ∈ primesTo x ↔ IsPrimaryPrime p ∧ N p ≤ x := by
  rw [primesTo,mem_gPrimaryPrimes,Nat.le_floor_iff hx,N,normG,B2S.norm_g]

def primeWeight (x : ℝ) (p : G) := log (N p)/x

def UniformPrime : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ ∀ {X : ℝ}, X₀ ≤ log X → ∀ {n : ℕ}, 0 < n → 32*(n:ℝ)^2 ≤ X →
    ∀ k ∈ rect n, ∀ l ∈ rect n, (∀ e : G, IsUnit e → phase2 e k = phase2 e l) →
    ∃ c : ℂ, ‖c‖ ≤ C ∧ ((k-l).re ≠ 0 → c = 0) ∧
      ∀ x : ℝ, 1 ≤ x → Astar X ≤ log x → x ≤ capX X →
      ‖poly2 (primesTo x) (fun p => (primeWeight x p:ℂ)) (k-l) - c*trend (k-l) x‖ ≤
        C/exp ((log X)^(0.11:ℝ))

end B2.Polar
end

/- PrimeAvg -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def avgWt (P : ℝ) (n : ℕ) (p : G) :=
  ∑ j ∈ range (dim (2*n)), if p ∈ primesTo (sectionX P n j) then
    primeWeight (sectionX P n j) p else 0

lemma cap_lb {P : ℝ} (hp : 0 < P) : 2*P ≤ capX P :=
  le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))

lemma avg_nonneg {P : ℝ} (hp : 0 < P) (n : ℕ) (p : G) : 0 ≤ avgWt P n p := by
  refine sum_nonneg fun j hj => ?_
  split
  next h =>
    have hx := (show 0 < 2*P by positivity).trans_le (sect_rng hp hj).1
    have hne := ((primesTo_mem hx.le).mp h).1.2.ne_zero
    have h1 : 1 ≤ N p := by rw [N,normG]; exact one_le_pow₀ (one_le_g hne)
    exact div_nonneg (log_nonneg h1) hx.le
  · exact le_rfl

lemma avg_lower {P : ℝ} (hp : 1 ≤ P) (n : ℕ) {p : G}
    (h : IsPrimaryPrime p ∧ P ≤ N p ∧ N p ≤ 2*P) :
    (dim (2*n):ℝ)*(log P/capX P) ≤ avgWt P n p := by
  have hp0 := zero_lt_one.trans_le hp
  rw [← card_range (dim (2*n)),← nsmul_eq_mul,← sum_const]
  unfold avgWt
  apply sum_le_sum
  intro j hj
  obtain ⟨hl,hu⟩ := sect_rng hp0 hj
  have hx := (show 0 < 2*P by positivity).trans_le hl
  rw [ite_eq_left ((primesTo_mem hx.le).mpr ⟨h.1,h.2.2.trans hl⟩),primeWeight]
  exact (div_le_div_of_nonneg_left (log_nonneg hp) hx hu).trans
    (div_le_div_of_nonneg_right (log_le_log hp0 h.2.1) hx.le)

lemma avg_kernel {P : ℝ} (hp : 0 < P) (n : ℕ) (k l : G) :
    ∑ p ∈ primesTo (capX P), (avgWt P n p:ℂ)*phase2 p k*star (phase2 p l) =
      ∑ j ∈ range (dim (2*n)), poly2 (primesTo (sectionX P n j))
        (fun p => (primeWeight (sectionX P n j) p : ℂ)) (k-l) := by
  have hc := (show 0 < 2*P by positivity).trans_le (cap_lb hp)
  simp only [avgWt,Complex.ofReal_sum,mul_assoc,← ph_diff,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hl,hu⟩ := sect_rng hp hj
  have hx := (show 0 < 2*P by positivity).trans_le hl
  have hs : primesTo (sectionX P n j) ⊆ primesTo (capX P) := by
    intro p h
    obtain ⟨h1,h2⟩ := (primesTo_mem hx.le).mp h
    exact (primesTo_mem hc.le).mpr ⟨h1,h2.trans hu⟩
  have he : (primesTo (capX P)).filter (fun p => p ∈ primesTo (sectionX P n j)) =
      primesTo (sectionX P n j) := by
    ext p
    exact mem_filter.trans ⟨And.right,fun h => ⟨hs h,h⟩⟩
  unfold poly2
  conv_rhs => lhs; rw [← he]
  simp only [sum_filter,apply_ite Complex.ofReal,ite_mul,Complex.ofReal_zero,zero_mul]

lemma avg_bound {P X C E : ℝ} (hp : 1 ≤ P) (hp' : Astar X ≤ log P)
    (hpx : P ≤ X) {n : ℕ} {k l : G} (hk : k ∈ rect n) (hl : l ∈ rect n)
    {c : ℂ} (hc : ‖c‖ ≤ C) (hc0 : (k-l).re ≠ 0 → c = 0)
    (hm : ∀ x : ℝ, 1 ≤ x → Astar X ≤ log x → x ≤ capX X →
      ‖poly2 (primesTo x) (fun p => (primeWeight x p:ℂ)) (k-l) - c*trend (k-l) x‖ ≤ E) :
    ‖∑ p ∈ primesTo (capX P), (avgWt P n p:ℂ)*phase2 p k*star (phase2 p l)‖ ≤
      (dim (2*n):ℝ)*(E + if l = k then C else 0) := by
  let F (j : ℕ) := poly2 (primesTo (sectionX P n j))
    (fun p => (primeWeight (sectionX P n j) p:ℂ)) (k-l)
  let H (j : ℕ) := c*trend (k-l) (sectionX P n j)
  have hp0 := zero_lt_one.trans_le hp
  have he (j : ℕ) (hj : j ∈ range (dim (2*n))) : ‖F j-H j‖ ≤ E := by
    obtain ⟨hl,hu⟩ := sect_rng hp0 hj
    have hh : P ≤ sectionX P n j := by linarith
    exact hm _ (hp.trans hh) (hp'.trans (log_le_log hp0 hh)) (hu.trans (by unfold capX; gcongr))
  have hE := norm_sum_le_of_le _ he
  rw [sum_const,nsmul_eq_mul,card_range,sum_sub_distrib] at hE
  have hH : ‖∑ j ∈ range (dim (2*n)), H j‖ ≤ (dim (2*n):ℝ)*(if l = k then C else 0) := by
    split
    · have h (j : ℕ) (_ : j ∈ range (dim (2*n))) : ‖H j‖ ≤ C := by
        rw [show H j = c * trend (k-l) (sectionX P n j) from rfl,norm_mul,trend,rot_norm,mul_one]
        exact hc
      simpa only [sum_const,nsmul_eq_mul,card_range] using norm_sum_le_of_le _ h
    next h => rw [show ∑ j ∈ range (dim (2*n)), H j = 0 from period_zero hk hl (Ne.symm h) hp0 hc0,
        norm_zero,mul_zero]
  rw [avg_kernel hp0,mul_add]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hE hH)

end B2.Polar
end

/- Rows -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma avg_rows {t S : Finset G} {P C V : ℝ} {n : ℕ} (hp : 1 ≤ P) (hl : 0 < log P)
    (hc : 0 < C) (hv : 0 < V) (ht : (t.card:ℝ) ≤ V)
    (hS : ∀ p ∈ S, IsPrimaryPrime p ∧ P ≤ N p ∧ N p ≤ 2*P)
    (he : ∀ k ∈ t, ∀ l ∈ t,
      ‖∑ p ∈ primesTo (capX P), (avgWt P n p:ℂ)*phase2 p k*star (phase2 p l)‖ ≤
        (dim (2*n):ℝ)*(C/V + if l = k then C else 0)) :
    GramBound t S (4*exp (4*π)*C*P/log P) := by
  have hp0 := zero_lt_one.trans_le hp
  have hd : 0 < (dim (2*n):ℝ) := Nat.cast_pos.mpr (dim_pos _)
  have hcap : 0 < capX P := by unfold capX; positivity
  let A := capX P / ((dim (2*n):ℝ)*log P)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨fun p => A * avgWt P n p,primesTo (capX P),?_,?_,?_,?_⟩
  · intro p h
    exact (primesTo_mem hcap.le).mpr ⟨(hS p h).1,(hS p h).2.2.trans (cap_lb hp0)⟩
  · intro p _
    exact mul_nonneg hA.le (avg_nonneg hp0 _ _)
  · intro p h
    exact le_trans (le_of_eq (by unfold A; field_simp))
      (mul_le_mul_of_nonneg_left (avg_lower hp n (hS p h)) hA.le)
  intro k hk
  have hpair (l : G) (h : l ∈ t) :
      ‖∑ p ∈ primesTo (capX P), ((A*avgWt P n p:ℝ):ℂ)*phase2 p k*star (phase2 p l)‖ ≤
        A*((dim (2*n):ℝ)*(C/V + if l = k then C else 0)) := by
    have heq (p : G) :
        ((A*avgWt P n p:ℝ):ℂ)*phase2 p k*star (phase2 p l) =
        (A:ℂ)*((avgWt P n p:ℂ)*phase2 p k*star (phase2 p l)) := by push_cast; ring
    simp_rw [heq]
    rw [← mul_sum,norm_mul,Complex.norm_real,Real.norm_of_nonneg hA.le]
    exact mul_le_mul_of_nonneg_left (he k hk l h) hA.le
  refine (sum_le_sum hpair).trans ?_
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',ite_eq_left hk]
  have hle : (t.card:ℝ)*(C/V) ≤ C :=
    (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ C/V)).trans_eq (by field_simp)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hle (le_refl C)) hd.le) hA.le).trans_eq ?_
  unfold A capX
  field_simp
  ring

theorem rows_of_uniform (hu : UniformPrime) : PrimeRows := by
  obtain ⟨C,Y,hC,hm⟩ := hu
  refine ⟨4*exp (4*π)*C,max Y 1,by positivity,?_⟩
  intro X P hX hp hlo hhi n hn hn' t S ht hs hco hS
  obtain ⟨hy,hx⟩ := max_le_iff.mp hX
  have hx0 : 0 < X := by
    have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
    exact (by positivity : 0 < 32*(n:ℝ)^2).trans_le hn'
  have hpx : P ≤ X := (log_le_log_iff (zero_lt_one.trans_le hp) hx0).mp hhi
  have hl : 0 < log P := (show 0 < Astar X by
    have : 0 < log X := by linarith
    unfold Astar
    positivity).trans_le hlo
  apply avg_rows (n:=n) hp hl hC (exp_pos _) hs hS
  intro k hk l hl
  obtain ⟨c,hc,hc0,h⟩ := hm hy hn hn' k (ht hk) l (ht hl) (hco k hk l hl)
  exact avg_bound hp hlo hpx (ht hk) (ht hl) hc hc0 h

theorem last_of_uniform (u : UniformPrime) (h : Halasz) : LastBound :=
  last_of_two (rows_of_uniform u) h

end B2.Polar
end

/- Diagonal -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma theta_uniform : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    ‖poly2 (primesTo x) (fun p => (primeWeight x p:ℂ)) 0‖ ≤ C := by
  obtain ⟨C,hc,he⟩ := gTheta_error 1 zero_lt_one
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨1+C/log 2,by positivity,?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hn' : (2:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have hg := (abs_le.mp (he _ hn)).2
  rw [rpow_one] at hg
  have hlog := log_le_log (by norm_num : (0:ℝ) < 2) hn'
  have h1 : C * ⌊x⌋₊ / log (⌊x⌋₊:ℝ) ≤ C*x/log 2 :=
    (div_le_div_of_nonneg_left (by positivity) h2 hlog).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.floor_le hx0.le) hc.le) h2.le)
  have heq : poly2 (primesTo x) (fun p => (primeWeight x p:ℂ)) 0 = ((gTheta ⌊x⌋₊ / x:ℝ):ℂ) := by
    have hp (p : G) : phase2 p 0 = 1 := by simp [phase2,arch]
    have hn (p : G) : N p = (gnorm p:ℝ) := (normG p).trans (B2S.norm_g p).symm
    simp only [poly2,hp,mul_one,primeWeight,hn,gTheta,primesTo,← Complex.ofReal_sum,← sum_div]
  rw [heq,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (gTheta_nonneg _) hx0.le),
    div_le_iff₀ hx0,add_mul,one_mul,div_mul_eq_mul_div]
  linarith only [h1,hg,Nat.floor_le hx0.le]

lemma avg_diag {P K : ℝ} (hp : 1 ≤ P) (n : ℕ) (k : G)
    (hb : ∀ x : ℝ, 2 ≤ x → ‖poly2 (primesTo x) (fun p => (primeWeight x p:ℂ)) 0‖ ≤ K) :
    ‖∑ p ∈ primesTo (capX P), (avgWt P n p:ℂ)*phase2 p k*star (phase2 p k)‖ ≤
      (dim (2*n):ℝ)*K := by
  have hp0 := zero_lt_one.trans_le hp
  rw [avg_kernel hp0,sub_self]
  refine (norm_sum_le_of_le _ (fun j hj => hb (sectionX P n j)
    ((show 2 ≤ 2*P by linarith).trans (sect_rng hp0 hj).1))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range]

lemma prime_diff {n : ℕ} {X : ℝ} (hn : 32*(n:ℝ)^2 ≤ X)
    {k l : G} (hk : k ∈ rect n) (hl : l ∈ rect n) (h : ∀ e : G, IsUnit e → phase2 e k = phase2 e l) :
    ‖g (k-l)‖ ≤ 2*√X ∧ ∀ e : G, IsUnit e → phase2 e (k-l) = 1 := by
  have he {z : G} (hz : z ∈ rect n) : ‖g z‖ ≤ √X := by
    apply le_sqrt_of_sq_le
    rw [← B2S.norm_g]
    have hc : (gnorm z:ℝ) ≤ ↑(32*n^2:ℕ) := Nat.cast_le.mpr (rect_norm hz)
    push_cast at hc
    exact hc.trans hn
  constructor
  · rw [map_sub,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (he hk) (he hl))
  intro e hu
  rw [ph_diff,h e hu,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,ph_norm]
  simp

end B2.Polar
end

/- Sharp -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

/-- Only nonprincipal angular-radial modes are required. The main coefficient
is allowed to depend on the mode and X, but must be independent of x. -/
def TwistedPrime : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ ∀ {X : ℝ}, 3 ≤ X → X₀ ≤ log X →
    ∀ d : G, d ≠ 0 → ‖g d‖ ≤ 2*√X → (∀ e : G, IsUnit e → phase2 e d = 1) →
    ∃ c : ℂ, (d.re ≠ 0 → c = 0) ∧
      ∀ x : ℝ, 1 ≤ x → Astar X ≤ log x → x ≤ capX X →
      ‖poly2 (primesTo x) (fun p => (primeWeight x p:ℂ)) d - c*trend d x‖ ≤
        C/exp ((log X)^(0.11:ℝ))

lemma avg_off {P X E : ℝ} (hp : 1 ≤ P) (hp' : Astar X ≤ log P)
    (hpx : P ≤ X) {n : ℕ} {k l : G} (hk : k ∈ rect n) (hl : l ∈ rect n)
    (hne : k ≠ l) {c : ℂ} (hc0 : (k-l).re ≠ 0 → c = 0)
    (hm : ∀ x : ℝ, 1 ≤ x → Astar X ≤ log x → x ≤ capX X →
      ‖poly2 (primesTo x) (fun p => (primeWeight x p:ℂ)) (k-l) - c*trend (k-l) x‖ ≤ E) :
    ‖∑ p ∈ primesTo (capX P), (avgWt P n p:ℂ)*phase2 p k*star (phase2 p l)‖ ≤
      (dim (2*n):ℝ)*E := by
  simpa only [ite_eq_right (Ne.symm hne),add_zero] using
    avg_bound hp hp' hpx hk hl (le_refl ‖c‖) hc0 hm

theorem rows_of_twisted (hu : TwistedPrime) : PrimeRows := by
  obtain ⟨C,Y,hC,hm⟩ := hu
  obtain ⟨K,hK,hb⟩ := theta_uniform
  refine ⟨4*exp (4*π)*(C+K),max Y 1,by positivity,?_⟩
  intro X P hX hp hlo hhi n hn hn' t S ht hs hco hS
  obtain ⟨hy,hx⟩ := max_le_iff.mp hX
  have hx3 : 3 ≤ X := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hx0 : 0 < X := by linarith
  have hpx : P ≤ X := (log_le_log_iff (zero_lt_one.trans_le hp) hx0).mp hhi
  have hl : 0 < log P := (show 0 < Astar X by
    have : 0 < log X := by linarith
    unfold Astar
    positivity).trans_le hlo
  apply avg_rows (n:=n) hp hl (add_pos hC hK) (exp_pos _) hs hS
  intro k hk l hl
  by_cases h : k = l
  · subst l
    rw [ite_eq_left rfl]
    refine (avg_diag hp n k hb).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_add_of_nonneg_of_le (by positivity) (by linarith)
  rw [ite_eq_right (Ne.symm h),add_zero]
  obtain ⟨hz,he⟩ := prime_diff hn' (ht hk) (ht hl) (hco k hk l hl)
  obtain ⟨c,hc0,he'⟩ := hm hx3 hy (k-l) (sub_ne_zero.mpr h) hz he
  refine (avg_off hp hlo hpx (ht hk) (ht hl) h hc0 he').trans ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right hK.le) (by positivity)) (by positivity)

theorem last_of_analytic (p : TwistedPrime) (h : Halasz) : LastBound :=
  last_of_two (rows_of_twisted p) h

end B2.Polar
end

/- Primary -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def idealLoss (y : ℝ) (F : G → ℂ) (v : ℝ) :=
  ∑ p ∈ gPrimaryPrimes ⌊y⌋₊, (1-(F p * arch 0 (-v) p).re)/(gnorm p:ℝ)

def Kus : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (y : ℝ) (F : G → ℂ), 3 ≤ y → Mult F →
    (∀ u, IsUnit u → F u = 1) → ∃ v : ℝ, |v| ≤ log y ∧
    ‖∑ z ∈ gPrimaryBall ⌊y⌋₊, F z‖ ≤ C*y*
      ((1+idealLoss y F v)*exp (-idealLoss y F v) + log (log y)/log y)

lemma invariant {F : G → ℂ} (hf : Mult F) (hu : ∀ u, IsUnit u → F u = 1)
    {u : G} (h : IsUnit u) (z : G) : F (u*z) = F z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [hf.2.2 u z h.ne_zero hz (by
    obtain ⟨w,rfl⟩ := h
    exact ⟨↑(w⁻¹),0,by simp⟩),hu u h,one_mul]

lemma ideal_loss {F : G → ℂ} (hf : Mult F) (hu : ∀ u, IsUnit u → F u = 1) (y v : ℝ) :
    loss y (fun z => F z * arch 0 (-v) z) = idealLoss y F v := by
  have he (u : G) (h : u ∈ gUnits) :
      (∑ a ∈ gPrimaryPrimes ⌊y⌋₊, (1-(F (u*a) * arch 0 (-v) (u*a)).re)/(gnorm (u*a):ℝ)) =
      idealLoss y F v := by
    have hh := (mem_gUnits_iff u).mp h
    have hN : N u = 1 := by rw [N,normG,← B2S.norm_g,gnorm_unit hh,Nat.cast_one]
    apply sum_congr rfl
    intro z _
    simp [invariant hf hu hh,arch,nmul,hN,gnorm_mul,gnorm_unit hh]
  unfold loss
  rw [sum_gPrimeBall_eq_sum_units_primary,sum_congr rfl he,sum_const,nsmul_eq_mul,card_gUnits]
  push_cast
  ring

lemma ideal_sum {F : G → ℂ} (hf : Mult F) (hu : ∀ u, IsUnit u → F u = 1)
    {y : ℝ} (hy : 0 ≤ y) :
    ∑ z ∈ disc y, F z = 4 * ∑ z ∈ gPrimaryBall ⌊y⌋₊, F z := by
  have he : disc y = gBall ⌊y⌋₊ := by
    ext z
    rw [disc_mem hy,mem_gBall,Nat.le_floor_iff hy,N,normG,B2S.norm_g]
  have hs : ∑ z ∈ gBallPos ⌊y⌋₊, F z = ∑ z ∈ gBall ⌊y⌋₊, F z := by
    apply sum_subset (filter_subset _ _)
    intro z hz hh
    have h : z = 0 := by_contra fun h => hh (mem_filter.mpr ⟨hz,h⟩)
    rw [h,hf.1]
  rw [he,← hs,sum_gBallPos_eq_sum_units_primary]
  have hh (u : G) (h : u ∈ gUnits) : ∑ z ∈ gPrimaryBall ⌊y⌋₊, F (u*z) =
      ∑ z ∈ gPrimaryBall ⌊y⌋₊, F z :=
    sum_congr rfl fun z _ => invariant hf hu ((mem_gUnits_iff _).mp h) z
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,card_gUnits]
  norm_num

lemma decay_decr {d a : ℝ} (hd : 0 ≤ d) (ha : d ≤ a) :
    (1+a)*exp (-a) ≤ (1+d)*exp (-d) := by
  have h : 1+a ≤ (1+d)*exp (a-d) := by
    nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (a-d))
      (by linarith : 0 ≤ 1+d),mul_nonneg hd (sub_nonneg.mpr ha)]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← exp_add,show a-d + -a = -d by ring]

theorem halasz_of_kus (h : Kus) : Halasz := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨8*C,by positivity,?_⟩
  intro y d F hy hd hdy hf hu hl
  obtain ⟨v,hv,he⟩ := h y F hy hf hu
  have hh := hl v hv
  rw [ideal_loss hf hu] at hh
  have h1 := decay_decr hd hh
  have hy' : 0 < log y := log_pos (by linarith)
  have h2 : log (log y)/log y ≤ (1+d)*exp (-d) := by
    refine le_trans ?_ (decay_decr hd hdy)
    rw [exp_neg,exp_log hy',← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) hy'.le
  rw [ideal_sum hf hu (by linarith),norm_mul,Complex.norm_ofNat]
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (by have : 0 < y := by linarith
        exact mul_nonneg hC.le this.le : 0 ≤ C*y)
  linarith only [he,h3]

end B2.Polar
end

theorem boxes_of_analytic (p : B2.Polar.TwistedPrime) (h : B2.Polar.Halasz) : (by
  classical
  exact
    let N := fun z : GaussianInt => (Zsqrtd.norm z : ℝ)
    let ι := GaussianInt.toComplex
    let B := fun f : GaussianInt → ℂ => f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y
    let J := fun (f : GaussianInt → ℂ) (j : ℕ) => (f = 0 ∧ j = 0) ∨ (j < 4 ∧ ∀ u, IsUnit u → f u = ι u ^ j)
    let D := fun (X Q M T : ℝ) (f : GaussianInt → ℂ) (j : ℕ) =>
     sInf {s : ℝ | ∃ (q : GaussianInt) (χ : GaussianInt → ℂ) (m : ℤ) (t : ℝ),
      1 ≤ N q ∧ N q ≤ Q ∧ (|m| : ℝ) ≤ M ∧ |t| ≤ T ∧
      (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u * ι u ^ m = 1) ∧
      s = (∑' z : GaussianInt, if Prime z ∧ N z ≤ X then
       (1-(f z * star (χ z) * Complex.exp (-Complex.I * (((j : ℝ)+m)*Complex.arg (ι z) + t*Real.log (N z)))).re)/N z else 0)/4}
    ∀ U : Set ℂ, Bornology.IsBounded U → MeasurableSet U → MeasureTheory.volume U = 1 →
    (∃ s : Finset (ℝ → ℂ), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧ frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) →
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ ∀ (X L H : ℝ) (f : GaussianInt → ℂ) (j : ℕ) (γ : ℂ),
    3 ≤ X → B f → J f j → L₀ ≤ L → L ≤ Real.log X ^ (1/100000 : ℝ) → Real.exp (L^(0.995 : ℝ)) ≤ H → H ≤ X →
    let Y := Real.sqrt H
    let R := Real.sqrt X
    let M := 2*L^30*R/Y+10*Real.log X
    40*Real.log L ≤ D X (if γ = 0 then 1 else L^4) M M f j →
    let A := fun v : ℂ => (∑' z : GaussianInt, if (ι z-v)/(Y : ℂ) ∈ U then f z * Complex.exp (2*Real.pi*Complex.I*(γ*ι z).re) else 0)/H
    (∫ v in Metric.closedBall (0 : ℂ) R, ‖A v‖) ≤ Real.pi * X * C * L^(-0.91 : ℝ)) := by
  exact boxes_of_last (B2.Polar.last_of_analytic p h)

theorem boxes_of_kus_twist (p : B2.Polar.TwistedPrime) (h : B2.Polar.Kus) : (by
  classical
  exact
    let N := fun z : GaussianInt => (Zsqrtd.norm z : ℝ)
    let ι := GaussianInt.toComplex
    let B := fun f : GaussianInt → ℂ => f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y
    let J := fun (f : GaussianInt → ℂ) (j : ℕ) => (f = 0 ∧ j = 0) ∨ (j < 4 ∧ ∀ u, IsUnit u → f u = ι u ^ j)
    let D := fun (X Q M T : ℝ) (f : GaussianInt → ℂ) (j : ℕ) =>
     sInf {s : ℝ | ∃ (q : GaussianInt) (χ : GaussianInt → ℂ) (m : ℤ) (t : ℝ),
      1 ≤ N q ∧ N q ≤ Q ∧ (|m| : ℝ) ≤ M ∧ |t| ≤ T ∧
      (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u * ι u ^ m = 1) ∧
      s = (∑' z : GaussianInt, if Prime z ∧ N z ≤ X then
       (1-(f z * star (χ z) * Complex.exp (-Complex.I * (((j : ℝ)+m)*Complex.arg (ι z) + t*Real.log (N z)))).re)/N z else 0)/4}
    ∀ U : Set ℂ, Bornology.IsBounded U → MeasurableSet U → MeasureTheory.volume U = 1 →
    (∃ s : Finset (ℝ → ℂ), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧ frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) →
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ ∀ (X L H : ℝ) (f : GaussianInt → ℂ) (j : ℕ) (γ : ℂ),
    3 ≤ X → B f → J f j → L₀ ≤ L → L ≤ Real.log X ^ (1/100000 : ℝ) → Real.exp (L^(0.995 : ℝ)) ≤ H → H ≤ X →
    let Y := Real.sqrt H
    let R := Real.sqrt X
    let M := 2*L^30*R/Y+10*Real.log X
    40*Real.log L ≤ D X (if γ = 0 then 1 else L^4) M M f j →
    let A := fun v : ℂ => (∑' z : GaussianInt, if (ι z-v)/(Y : ℂ) ∈ U then f z * Complex.exp (2*Real.pi*Complex.I*(γ*ι z).re) else 0)/H
    (∫ v in Metric.closedBall (0 : ℂ) R, ‖A v‖) ≤ Real.pi * X * C * L^(-0.91 : ℝ)) := by
  exact boxes_of_analytic p (B2.Polar.halasz_of_kus h)
