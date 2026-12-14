import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.G04

-- Height
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R40.PAdic R42
variable {p : ℕ} [hp : Fact p.Prime]
theorem height_nat (p : ℕ) [h : Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    1 ≤ ‖(n:ℂ_[p])‖ * (n:ℝ) := by
  rw [cp_pow p hn]
  have pos : 0 < (p:ℝ) := by exact_mod_cast h.out.pos
  rw [← div_eq_inv_mul,one_le_div (by positivity)]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (pow_multiplicity_dvd p n)
theorem height (p : ℕ) [Fact p.Prime] {n : ℤ} (hn : n ≠ 0) :
    1 ≤ ‖(n:ℂ_[p])‖ * ‖(n:ℝ)‖ := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,Int.cast_natCast,Int.cast_natCast,Real.norm_of_nonneg (by positivity)]
    rw [Int.ofNat_eq_natCast,ne_eq,Int.natCast_eq_zero] at hn
    exact height_nat p hn
  | negSucc n =>
    rw [Int.negSucc_eq,Int.cast_neg,norm_neg,Int.cast_neg,norm_neg,← Nat.cast_succ,
      Int.cast_natCast,Int.cast_natCast,Real.norm_of_nonneg (by positivity)]
    exact height_nat p (by omega)
theorem squeeze_det {r n : ℕ} {A C : ℝ} (ha : 1 ≤ A) :
    (C/(A^4*2)^n)^r * ((r+r).factorial * (A^(n+n))^(r+r)) =
    (r+r).factorial * C^r / (2:ℝ)^(n*r) := by
  have a := zero_lt_one.trans_le ha
  have e : (A^(n+n))^(r+r) = ((A^4)^n)^r := by
    rw [← pow_mul,← pow_mul,← pow_mul]
    congr 1
    ring
  rw [e,mul_pow,div_pow,mul_pow,pow_mul (2:ℝ)]
  field_simp
def Growth (f : ℕ → ℤ) :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ m : ℕ, 0 < m → ‖(f m:ℝ)‖ ≤ A^m
theorem singular {f : ℕ → ℤ} {a : ℂ_[p] → ℂ_[p]}
    (h : Expansion (fun n => (f n : ℂ_[p])) a) (g : Growth f) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ n in atTop, (hankel f d n).det = 0 := by
  obtain ⟨A,ha,hf⟩ := g
  have pa := zero_lt_one.trans_le ha
  have b : 1 ≤ A^4*2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) one_le_two
  obtain ⟨r,C,hr,hc,e⟩ := small_det h (fun _ _ => IsUltrametricDist.norm_intCast_le_one _ _) b
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((r+r).factorial * C^r) (one_lt_two : (1:ℝ)<2)
  refine ⟨r+r,by omega,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (r+r+(r+r))] with n hn nd
  by_contra d
  have x := height p d
  rw [Int.cast_det,Int.cast_det] at x
  have y := mul_le_mul (e n (by omega)) (real_det (fun i => (f i:ℝ)) ha hf n (r+r)
    (by omega) nd) (norm_nonneg _) (by positivity)
  rw [squeeze_det ha, ← not_lt] at y
  have gt : N ≤ n*r := hn.trans (Nat.le_mul_of_pos_right _ hr)
  exact y (lt_of_lt_of_le ((div_lt_one (by positivity)).mpr
    (hN.trans_le (pow_le_pow_right₀ one_le_two gt))) x)
end R43
end
end

-- Recurrence
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
variable {r d n : ℕ} {A : Type} [CommRing A]
variable {f : ℕ → A}
def Recurrent (f : ℕ → A) :=
  ∃ (r N : ℕ) (q : Fin (r+1) → A), q 0 ≠ 0 ∧ q (Fin.last r) ≠ 0 ∧
    ∀ m ≥ N, run f q m=0
theorem recurrent [IsDomain A]
    (h : ∃ d : ℕ, ∀ᶠ n in atTop, (hankel f d n).det = 0) : Recurrent f := by
  classical
  have s := Nat.find_spec h
  have a : Nat.find h ≠ 0 := by
    intro y
    obtain ⟨m,hm⟩ := s.exists
    rw [y,det_isEmpty] at hm
    exact one_ne_zero hm
  obtain ⟨r,e⟩ := Nat.exists_eq_succ_of_ne_zero a
  rw [e] at s
  obtain ⟨K,hK⟩ := eventually_atTop.1 s
  have v : ∃ m ≥ K+1, (hankel f r m).det ≠ 0 := by
    by_contra! b
    have g : Nat.find h ≤ r := Nat.find_min' h (eventually_atTop.2 ⟨_,b⟩)
    omega
  obtain ⟨_ | n,hn,w⟩ := v
  · omega
  obtain ⟨q,hq,t⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hK n (by omega))
  rw [kernels] at t
  have u := lead w hq t
  have z : ∀ i < r, run f q (n+1+i)=0 := by
    intro i hi
    rw [show n+1+i=n+(i+1) by omega]
    exact t _ (by omega)
  exact ⟨r,n+1,q,u,fun y => hq (rigid w _ y z),
    propagate (rigid w) (fun j hj => hK j (by omega)) u z⟩
theorem rational {p : ℕ} [Fact p.Prime] {f : ℕ → ℤ} {a : ℂ_[p] → ℂ_[p]}
    (h : R42.Expansion (fun n => (f n : ℂ_[p])) a) (g : Growth f) : Recurrent f := by
  obtain ⟨d,_,y⟩ := singular h g
  exact recurrent ⟨d,y⟩
end R43
end
end

-- ExactPowers
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R42
variable {K : Type} [NormedField K] {B : ℝ} {z c : K} {a : K → K} {s : Finset K}
theorem tail_small {g : ℕ → K} (h : Expansion g a)
    (t : ∀ z, z ∈ s ↔ Live a z) (B : ℝ) (hb : 0 < B) :
    Decays B (g - powers s a) := by
  classical
  obtain ⟨r,hr⟩ := h B hb
  obtain ⟨C,hC,c⟩ := hr (r∪s) subset_union_left
  refine ⟨C,hC,?_⟩
  intro n hn
  have e : powers s a n = powers (r∪s) a n := by
    apply sum_subset subset_union_right
    intro z _ hzs
    by_cases hz : z=0
    · rw [hz,zero_pow hn.ne',mul_zero]
    have y : a z=0 := Classical.byContradiction fun w => hzs ((t _).mpr ⟨hz,w⟩)
    rw [y,zero_mul]
  rw [Pi.sub_apply,e]
  exact c n hn
theorem recurrent_powers [IsUltrametricDist K] [CharZero K] {f : ℕ → ℤ}
    (h : Expansion (fun n => (f n:K)) a) (e : Recurrent f) :
    ∃ s : Finset K, (∀ z, z ∈ s ↔ Live a z) ∧ (∀ z ∈ s, IsAlgebraic ℚ z) ∧
      ∀ᶠ n in atTop, (f n:K) = powers s a n := by
  obtain ⟨r,N,q,q0,_,y⟩ := e
  obtain ⟨s,t,u⟩ := support_finite h q0 y
  refine ⟨s,t,u,?_⟩
  let c := fun i => (q i:K)
  have v : ∀ m ≥ N, run ((fun n => (f n:K))-powers s a) c m = 0 := by
    intro m hm
    rw [run_diff,Pi.sub_apply,mapped K y _ hm,value_apply]
    have l : ∑ z ∈ s, a z*value c z*z^m = 0 := by
      apply sum_eq_zero
      intro z hz
      obtain ⟨z0,az⟩ := (t _).mp hz
      rw [capture h (mapped K y) z0 az,mul_zero,zero_mul]
    rw [l,sub_zero]
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
  exact sub_eq_zero.mp (vanishes v (fun i => IsUltrametricDist.norm_intCast_le_one _ _)
    (Int.cast_ne_zero.mpr q0) (tail_small h t) n hn hn')
theorem exact_powers {p : ℕ} [Fact p.Prime] {f : ℕ → ℤ} {a : ℂ_[p] → ℂ_[p]}
    (h : Expansion (fun n => (f n:ℂ_[p])) a) (g : Growth f) :
    ∃ s : Finset ℂ_[p], (∀ z, z ∈ s ↔ Live a z) ∧ (∀ z ∈ s, IsAlgebraic ℚ z) ∧
      ∀ᶠ n in atTop, (f n:ℂ_[p]) = powers s a n :=
  recurrent_powers h (rational h g)
end R43
end
end

-- Archimedean
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R42
variable {K : Type} [Field K] [CharZero K]
abbrev Hub (K : Type) [Field K] [CharZero K] := ↥(algebraicClosure ℚ K)
def arch (K : Type) [Field K] [CharZero K] : Hub K →ₐ[ℚ] ℂ := IsAlgClosed.lift
def incl (K : Type) [Field K] [CharZero K] : Hub K →ₐ[ℚ] K := (algebraicClosure ℚ K).val
variable {p : ℕ} [Fact p.Prime] {f : ℕ → ℤ} {a : ℂ_[p] → ℤ}
theorem lift_sum {s : Finset K} (h : ∀ z ∈ s, IsAlgebraic ℚ z) :
    ∃ t : Finset (Hub K), ∀ z, z ∈ t ↔ incl K z ∈ s := by
  classical
  let ι : s → Hub K := fun z => ⟨z.val,mem_algebraicClosure_iff.mpr (h _ z.property)⟩
  refine ⟨s.attach.image ι,fun z => ?_⟩
  rw [mem_image]
  constructor
  · rintro ⟨w,_,rfl⟩
    exact w.property
  intro l
  refine ⟨⟨_,l⟩,mem_attach _ _,?_⟩
  rfl
def Presented (f : ℕ → ℤ) (a : ℂ_[p] → ℤ) :=
  ∃ t : Finset (Hub ℂ_[p]),
    (∀ z, z ∈ t ↔ z ≠ 0 ∧ a (incl ℂ_[p] z) ≠ 0) ∧
    ∀ᶠ n in atTop, (f n:ℂ)=∑ z ∈ t, (a (incl ℂ_[p] z):ℂ)*(arch ℂ_[p] z)^n
theorem present (h : Expansion (fun n => (f n:ℂ_[p])) (fun z => (a z:ℂ_[p]))) (g : Growth f) :
    Presented f a := by
  classical
  obtain ⟨s,hs,ha,he⟩ := exact_powers h g
  obtain ⟨t,ht⟩ := lift_sum ha
  refine ⟨t,fun z => ?_,?_⟩
  · rw [ht,hs]
    simp only [Live,ne_eq,map_eq_zero,Int.cast_eq_zero]
  have w : t.image (incl ℂ_[p]) = s := by
    ext z
    rw [mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (ht _).mp hx
    intro hz
    let x : Hub ℂ_[p] := ⟨z,mem_algebraicClosure_iff.mpr (ha _ hz)⟩
    exact ⟨x,(ht _).mpr hz,rfl⟩
  filter_upwards [he] with n hn
  have y : (f n:Hub ℂ_[p]) = ∑ z ∈ t, (a (incl ℂ_[p] z):Hub ℂ_[p])*z^n := by
    apply (incl ℂ_[p]).injective
    simp only [map_sum,map_mul,map_intCast,map_pow]
    rw [hn,powers,← w]
    exact sum_image (f:=fun z => (a z:ℂ_[p])*z^n) (g:=⇑(incl ℂ_[p])) (incl ℂ_[p]).injective.injOn
  simpa only [map_sum,map_mul,map_intCast,map_pow] using congrArg (arch ℂ_[p]) y
end R43
end
end

-- ComplexSide
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R42
variable {p : ℕ} [Fact p.Prime] {f : ℕ → ℤ} {a : ℂ_[p] → ℤ}
variable {x y : ℂ} {D : ℝ}
def coord (a : ℂ_[p] → ℤ) (x : ℂ) : ℤ :=
  Function.extend (⇑(arch ℂ_[p])) (fun z => a (incl ℂ_[p] z)) (fun _ => 0) x
theorem coord_at (a : ℂ_[p] → ℤ) (z : Hub ℂ_[p]) :
    coord a (arch ℂ_[p] z) = a (incl ℂ_[p] z) :=
  (show Function.Injective (⇑(arch ℂ_[p])) from (arch ℂ_[p]).injective).extend_apply _ _ _
theorem coord_origin (h : coord a x ≠ 0) : ∃ z, arch ℂ_[p] z = x := by
  by_contra b
  exact h (Function.extend_apply' _ _ _ b)
theorem Presented.complex (h : Presented f a) :
    ∃ s : Finset ℂ, (∀ z ∉ s, z ≠ 0 → coord a z = 0) ∧
      ∀ᶠ n in atTop, (f n:ℂ)=powers s (fun w => (coord a w:ℂ)) n := by
  classical
  obtain ⟨t,ht,e⟩ := h
  refine ⟨t.image (⇑(arch ℂ_[p])),?_,?_⟩
  · intro z hz y
    by_contra b
    obtain ⟨u,rfl⟩ := coord_origin b
    apply hz
    rw [coord_at] at b
    exact mem_image_of_mem _ ((ht _).mpr ⟨fun v => y (by rw [v,map_zero]),b⟩)
  filter_upwards [e] with n hn
  rw [hn,powers,sum_image (g:=⇑(arch ℂ_[p])) (arch ℂ_[p]).injective.injOn]
  simp only [coord_at]
def Bound (D : ℝ) (u : ℕ → ℂ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖u n‖ ≤ C*D^n
theorem force {s : Finset ℂ} {u : ℕ → ℂ} {c : ℂ → ℂ}
    (h : Bound D u) (d : 0 < D) (e : ∀ᶠ n in atTop, u n=powers s c n)
    (hx : x ∈ s) (w : D < ‖x‖) : c x=0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 e
  obtain ⟨C,hC,t⟩ := h
  have y : Decays D⁻¹ (powers s (fun z => c z*z^N)) := by
    refine ⟨C*D^N,by positivity,?_⟩
    intro n hn
    have l := t (N+n) (by omega)
    rw [hN _ (by omega),pow_add] at l
    simp only [powers,pow_add,← mul_assoc] at l
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact l
  have a := unique_large (z:=x) (by positivity) (by rw [← div_eq_mul_inv];exact (one_lt_div d).mpr w) hx y
  exact (mul_eq_zero.mp a).resolve_right (pow_ne_zero _ (norm_pos_iff.mp (d.trans w)))
end R43
end
end

-- Bounds
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R42
variable {p : ℕ} [Fact p.Prime] {f : ℕ → ℤ} {a : ℂ_[p] → ℤ}
variable {x y : ℂ} {D : ℝ}
theorem Bound.growth (h : Bound D (fun n => (f n:ℂ))) : Growth f := by
  obtain ⟨C,hC,b⟩ := h
  let L := max 1 C
  let U := max 1 |D|
  have l : 1 ≤ L := le_max_left _ _
  have u : 1 ≤ U := le_max_left _ _
  refine ⟨L*U,one_le_mul_of_one_le_of_one_le l u,?_⟩
  intro n hn
  rw [← Complex.norm_real,Complex.ofReal_intCast,mul_pow]
  apply (b n hn).trans
  have e : C ≤ L^n := (le_max_right (1:ℝ) C).trans
    (by simpa only [pow_one] using (pow_le_pow_right₀ l hn))
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((abs_pow D n).le.trans (pow_le_pow_left₀ (abs_nonneg D) (le_max_right _ _) _))) hC).trans
    (mul_le_mul_of_nonneg_right e (pow_nonneg (zero_le_one.trans u) _))
theorem pair_growth (h : Bound D (fun n => (f n:ℂ) + x^n + y^n)) (d : 0 ≤ D) : Growth f := by
  obtain ⟨C,hC,b⟩ := h
  let M := max D (max ‖x‖ ‖y‖)
  have z : 0 ≤ M := d.trans (le_max_left _ _)
  suffices t : Bound M (fun n => (f n:ℂ)) from t.growth
  refine ⟨C+1+1,by positivity,?_⟩
  intro n hn
  have v := b n hn
  have t := norm_sub_le ((f n:ℂ)+x^n+y^n) (y^n)
  have j := norm_sub_le ((f n:ℂ)+x^n) (x^n)
  rw [add_sub_cancel_right,norm_pow] at t j
  rw [add_mul,add_mul,one_mul]
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d (show D≤M from le_max_left _ _) n) hC
  exact j.trans (add_le_add (t.trans (add_le_add (v.trans e)
    (pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans (le_max_right _ _)) _)))
    (pow_le_pow_left₀ (norm_nonneg _) ((le_max_left _ _).trans (le_max_right _ _)) _))
theorem square_bound {C : ℝ} (hd : 0 ≤ D) (e : ∀ n : ℕ, 0 < n → (f n:ℝ)^2 ≤ C^2 * D^n) :
    Bound (Real.sqrt D) (fun n => (f n:ℂ)) := by
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro n hn
  dsimp only
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_abs,← pow_mul,mul_comm n, pow_mul,Real.sq_sqrt hd]
  exact e n hn
end R43
end
end

-- Negative
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R42
variable {p : ℕ} [Fact p.Prime] {f : ℕ → ℤ} {a : ℂ_[p] → ℤ}
variable {x y : ℂ} {D : ℝ}
theorem Presented.ceiling (h : Presented f a) (u : Bound D (fun n => (f n:ℂ)))
    (d : 0 < D) (e : coord a x ≠ 0) : ‖x‖ ≤ D := by
  obtain ⟨s,t,v⟩ := h.complex
  by_contra! b
  have k : x ∈ s := Classical.byContradiction fun y => e (t x y (norm_pos_iff.mp (d.trans b)))
  exact e (Int.cast_eq_zero.mp (force u d v k b))
theorem enlarged (h : Presented f a) (x y : ℂ) :
    ∃ s : Finset ℂ, x ∈ s ∧ y ∈ s ∧
      ∀ᶠ n in atTop, (f n:ℂ)=powers s (fun w => (coord a w:ℂ)) n := by
  classical
  obtain ⟨s,t,v⟩ := h.complex
  refine ⟨insert x (insert y s),by simp,by simp,?_⟩
  filter_upwards [v,eventually_gt_atTop 0] with n hn h0
  rw [hn]
  apply sum_subset ((subset_insert y s).trans (subset_insert _ _))
  intro z _ hz
  by_cases e : z=0
  · rw [e,zero_pow h0.ne',mul_zero]
  simp only [t z hz e,Int.cast_zero,zero_mul]
theorem Presented.sign (h : Presented f a)
    (u : Bound D (fun n => (f n:ℂ) + x^n + y^n)) (d : 0 < D) (b : D < ‖x‖) :
    coord a x < 0 := by
  classical
  obtain ⟨s,hx,hy,v⟩ := enlarged h x y
  let c (z : ℂ) := (coord a z : ℂ) + (if z=x then 1 else 0) + (if z=y then 1 else 0)
  have e : ∀ᶠ n in atTop, (f n:ℂ) + x^n + y^n = powers s c n := by
    filter_upwards [v] with n hn
    rw [hn]
    simp only [powers,c,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',hx,hy,ite_true]
  have j : c x = 0 := force u d e hx b
  by_cases eq : x=y
  · simp only [c,eq,ite_true] at j
    have z : coord a y + 1 + 1 = 0 := by exact_mod_cast j
    rw [eq]
    omega
  simp only [c,ite_true,ite_eq_right eq,add_zero] at j
  have z : coord a x + 1 = 0 := by exact_mod_cast j
  omega
theorem Presented.descend {b : ℂ_[p] → ℤ} {g : ℕ → ℤ}
    (v : Presented g b) {k : ℕ} (u : Bound D (fun n => (g n:ℂ))) (d : 0 < D)
    (e : coord a x < 0) (nz : x ≠ 0) (r : ∀ z ≠ 0, a z < 0 → b (z^k) ≠ 0) :
    ‖x‖^k ≤ D := by
  obtain ⟨z,rfl⟩ := coord_origin e.ne
  rw [coord_at] at e
  rw [← norm_pow,← map_pow]
  apply v.ceiling u d
  rw [coord_at,map_pow]
  apply r _ _ e
  exact (map_ne_zero_iff _ (incl ℂ_[p]).injective).mpr
    (fun h => nz (by rw [h,map_zero]))
end R43
end
end

-- Amplification
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R42
variable {p : ℕ} [Fact p.Prime] {f : ℕ → ℤ} {a : ℂ_[p] → ℤ}
variable {x y : ℂ} {D : ℝ}
theorem root_cut {u v C : ℝ} (hv : 0 < v)
    (h : ∀ n : ℕ, ∃ k ≥ n, u^k ≤ C*v^k) : u ≤ v := by
  by_contra! b
  have z := (one_lt_div hv).mpr b
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C z
  obtain ⟨k,hk,t⟩ := h n
  have e := hn.trans_le (pow_le_pow_right₀ z.le hk)
  rw [div_pow,lt_div_iff₀ (by positivity)] at e
  exact t.not_gt e
def Expands (f : ℕ → ℤ) (a : ℂ_[p] → ℤ) :=
  Expansion (fun n => (f n:ℂ_[p])) (fun z => (a z:ℂ_[p]))
def Sends (a : ℂ_[p] → ℤ) (g : ℕ → ℕ → ℤ) :=
  ∀ n : ℕ, ∃ k ≥ n, ∃ b : ℂ_[p] → ℤ, Expands (g k) b ∧
    ∀ z ≠ 0, a z < 0 → b (z^k) ≠ 0
theorem amplify {g : ℕ → ℕ → ℤ}
    (b : Bound ((p:ℝ)^11) (fun n => (f n:ℂ) + x^n + y^n))
    (w : ∀ k, Bound (Real.sqrt ((p:ℝ)^(23*k+25))) (fun n => (g k n:ℂ)))
    (h : Expands f a) (r : Sends a g) : ‖x‖^2 ≤ (p:ℝ)^23 := by
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have pp := zero_lt_one.trans_le p1
  by_cases m : ‖x‖ ≤ (p:ℝ)^11
  · apply (pow_le_pow_left₀ (norm_nonneg _) m 2).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ p1 (by decide)
  have u := present (a:=a) h (pair_growth b (by positivity))
  have v := lt_of_not_ge m
  have d := u.sign b (by positivity) v
  refine root_cut (C:=(p:ℝ)^25) (by positivity) ?_
  intro n
  obtain ⟨k,hk,c,hc,t⟩ := r n
  have l := present (a:=c) hc (w k).growth
  have z := l.descend (w k) (by positivity) d (norm_pos_iff.mp (lt_trans (by positivity) v)) t
  refine ⟨k,hk,?_⟩
  have y := pow_le_pow_left₀ (by positivity) z 2
  rw [Real.sq_sqrt (by positivity),← pow_mul,mul_comm k,pow_mul,pow_add,pow_mul,mul_comm _ ((p:ℝ)^25)] at y
  exact y
theorem shrink {z : ℂ} (h : ‖(p:ℂ)^6*z‖^2 ≤ (p:ℝ)^23) :
    ‖z‖^2 ≤ (p:ℝ)^11 := by
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_mul,norm_pow,Complex.norm_natCast,mul_pow,← pow_mul,
    show (23:ℕ)=6*2+11 by decide,pow_add] at h
  exact le_of_mul_le_mul_left h (by positivity)
end R43
end
end
