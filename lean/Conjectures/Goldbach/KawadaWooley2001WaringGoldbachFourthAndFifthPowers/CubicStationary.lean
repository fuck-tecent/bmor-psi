import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.CubicWeyl

noncomputable section
open Finset Polynomial
open AnalyticNumberTheory.ExponentialSums
open KawadaWooley.QuarticMinor KawadaWooley.QuarticCompletion

namespace KawadaWooley.CubicStationary

def F (h x : ℤ) := 4*h*x^3+6*h^2*x^2+4*h^3*x+h^4
def D (h x : ℤ) := 12*h*x^2+12*h^2*x+4*h^3

theorem range_residues {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ z, f z = ∑ n ∈ range q, f (n:ZMod q) := by
  apply sum_bij (fun z _ => z.val) (fun z _ => mem_range.mpr z.val_lt)
  · intro x _ y _ he; exact ZMod.val_injective q he
  · intro n hn; exact ⟨(n:ZMod q),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hn)⟩
  · intro z _; simp

private theorem split_range {d : ℕ} (hd : 0 < d) (f : ℕ → ℂ) :
    (∑ n ∈ range (d^2), f n) = ∑ r ∈ range d, ∑ u ∈ range d, f (r+d*u) := by
  rw [← sum_product (f := fun z : ℕ × ℕ => f (z.1+d*z.2))]
  apply sum_bij' (fun n _ => (HMod.hMod n d,n/d)) (fun z _ => z.1+d*z.2)
  · intro n hn
    rw [mem_product]
    exact ⟨mem_range.mpr (Nat.mod_lt _ hd),mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by simpa [pow_two] using mem_range.mp hn))⟩
  · intro z hz
    obtain ⟨hr,hu⟩ := mem_product.mp hz
    apply mem_range.mpr
    have hr' := mem_range.mp hr
    have hu' := mem_range.mp hu
    have h := Nat.mul_le_mul_left d (show z.2+1 ≤ d by omega)
    nlinarith only [h,hr']
  · intro n _; exact Nat.mod_add_div n d
  · intro z hz
    have hr := mem_range.mp (mem_product.mp hz).1
    ext
    · simp [Nat.mod_eq_of_lt hr]
    · simp [Nat.add_mul_div_left,hd,Nat.div_eq_of_lt hr]
  · intro n _; rw [Nat.mod_add_div]

theorem phase_integer (a h : ℤ) (x : ℕ) {q : ℕ} [NeZero q] :
    rationalPhase (q := q) a h x = e ((a:ℝ)*((F h x:ℤ):ℝ)/q) := by
  rw [rationalPhase_integer]
  apply congrArg e
  unfold F cubic
  push_cast
  ring

private theorem block_phase (a h : ℤ) (r u : ℕ) {d : ℕ} (hd : 0 < d) :
    e ((a:ℝ)*(F h (r+d*u):ℝ)/(d:ℝ)^2) =
    e ((a:ℝ)*(F h r:ℝ)/(d:ℝ)^2)*e (((a*D h r:ℤ):ℝ)*(u:ℝ)/d) := by
  let z : ℤ := a*((12*h*r+6*h^2)*(u:ℤ)^2+4*h*d*(u:ℤ)^3)
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : (a:ℝ)*(F h (r+d*u):ℝ)/(d:ℝ)^2 = (z:ℝ) +
      ((a:ℝ)*(F h r:ℝ)/(d:ℝ)^2 + ((a*D h r:ℤ):ℝ)*(u:ℝ)/d) := by
    dsimp [F,D,z]
    push_cast
    field_simp
    ring
  rw [he,e_add,e_intCast,one_mul,e_add]

theorem linear_complete {d : ℕ} [NeZero d] (c : ℤ) :
    (∑ u ∈ range d, e ((c:ℝ)*(u:ℝ)/d)) = if (c:ZMod d)=0 then (d:ℂ) else 0 := by
  have he (u : ℕ) : e ((c:ℝ)*(u:ℝ)/d) = ZMod.stdAddChar ((u:ZMod d)*(c:ZMod d)) := by
    rw [show (u:ZMod d)*(c:ZMod d) = (((u:ℤ)*c:ℤ):ZMod d) by push_cast; ring, ZMod.stdAddChar_coe]
    unfold e
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [← range_residues (fun x : ZMod d => ZMod.stdAddChar (x*(c:ZMod d))),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d),ZMod.card]
  split_ifs <;> simp

/-- Untwisted coefficient at a square denominator, evaluated by stationary phase on each
residue class modulo d. -/
theorem square_identity {d : ℕ} [NeZero d] (a h : ℤ) :
    completeCoeff a h (0:ZMod (d^2)) = (d:ℂ)*∑ r ∈ (range d).filter
      (fun r : ℕ => ((a*D h r:ℤ):ZMod d)=0), e ((a:ℝ)*(F h r:ℝ)/(d:ℝ)^2) := by
  rw [completeCoeff,ZMod.dft_apply_zero,range_residues,split_range (NeZero.pos d)]
  have hb (r u : ℕ) : rationalPhase (q := d^2) a h ((r+d*u:ℕ):ZMod (d^2)) =
      e ((a:ℝ)*(F h r:ℝ)/(d:ℝ)^2)*e (((a*D h r:ℤ):ℝ)*(u:ℝ)/d) := by
    rw [phase_integer,Nat.cast_pow,Nat.cast_add,Nat.cast_mul]
    exact block_phase a h r u (NeZero.pos d)
  simp_rw [hb,← mul_sum,linear_complete]
  rw [Finset.mul_sum,Finset.sum_filter]
  apply sum_congr rfl
  intro r _
  split_ifs <;> simp [mul_comm]


private theorem bound_stationary_roots {p : ℕ} [Fact p.Prime] (a h : ℤ)
    (hlead : (12:ZMod p)*(a:ZMod p)*(h:ZMod p) ≠ 0) (S : Finset ℕ)
    (hroot : ∀ r ∈ S, ((a*D h r:ℤ):ZMod p)=0)
    (hinj : Set.InjOn (fun r : ℕ => (r:ZMod p)) S) : S.card ≤ 2 := by
  let G : (ZMod p)[X] := C (12*(a:ZMod p)*h)*X^2+C (12*(a:ZMod p)*(h:ZMod p)^2)*X+C (4*(a:ZMod p)*(h:ZMod p)^3)
  have he {r : ℕ} (hr : r ∈ S) : G.eval (r:ZMod p) = 0 := by
    have hx := hroot r hr
    simp only [D,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast] at hx
    simp only [G,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    linear_combination hx
  have hG : G ≠ 0 := by
    intro hz
    have hx := congrArg (fun F : (ZMod p)[X] => F.coeff 2) hz
    simp only [G,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero,ite_true,ite_false,
      Nat.reduceEqDiff,add_zero] at hx
    exact hlead hx
  have hdeg : G.natDegree ≤ 2 := by dsimp [G]; compute_degree
  have hcard : S.card ≤ G.roots.toFinset.card := by
    apply card_le_card_of_injOn (fun r : ℕ => (r:ZMod p))
    · intro r hr
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG).mpr (he hr))
    · exact hinj
  exact hcard.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' G).trans hdeg))

/-- At a prime square denominator each nonsingular shifted quartic difference has at most
two stationary classes, giving an absolute square-root bound. -/
theorem prime_square_bound {p : ℕ} [Fact p.Prime] (a h : ℤ)
    (hlead : (12:ZMod p)*(a:ZMod p)*(h:ZMod p) ≠ 0) :
    ‖completeCoeff a h (0:ZMod (p^2))‖ ≤ 2*(p:ℝ) := by
  let S := (range p).filter fun r : ℕ => ((a*D h r:ℤ):ZMod p)=0
  have hbound := bound_stationary_roots a h hlead S (fun r hr => (mem_filter.mp hr).2) (by
    intro n hn m hm hx
    have hx' := congrArg ZMod.val hx
    have hn' := mem_range.mp (mem_filter.mp hn).1
    have hm' := mem_range.mp (mem_filter.mp hm).1
    simpa only [ZMod.val_natCast_of_lt hn',ZMod.val_natCast_of_lt hm'] using hx')
  rw [square_identity,norm_mul,Complex.norm_natCast]
  have hsum : ‖∑ r ∈ S,e ((a:ℝ)*(F h r:ℝ)/(p:ℝ)^2)‖ ≤ (S.card:ℝ) := by
    exact (norm_sum_le _ _).trans_eq (by simp [norm_e])
  exact (mul_le_mul_of_nonneg_left (hsum.trans (show (S.card:ℝ) ≤ 2 by exact_mod_cast hbound)) (Nat.cast_nonneg p)).trans_eq (by ring)


theorem stationary_class_card {p : ℕ} [Fact p.Prime] (a h : ℤ) (s : ℕ) (hs : 0 < s)
    (hlead : (12:ZMod p)*(a:ZMod p)*(h:ZMod p) ≠ 0) :
    ((range (p^s)).filter fun r : ℕ => ((a*D h r:ℤ):ZMod (p^s))=0).card ≤ 2 := by
  let d := p^s
  let S := (range d).filter fun r : ℕ => ((a*D h r:ℤ):ZMod d)=0
  have hdiv : p ∣ d := dvd_pow_self _ hs.ne'
  let π := ZMod.castHom hdiv (ZMod p)
  have hroot (r : ℕ) (hr : r ∈ S) : ((a*D h r:ℤ):ZMod p) = 0 := by
    have ht := congrArg π (mem_filter.mp hr).2
    simpa only [map_intCast,map_zero] using ht
  have hi : Set.InjOn (fun r : ℕ => (r:ZMod p)) S := by
    intro x hx y hy hxy
    let k : ℤ := 12*a*h*((x:ℤ)+y+h)
    have hk : (k:ZMod p) ≠ 0 := by
      dsimp [k]
      push_cast
      apply mul_ne_zero hlead
      intro hz
      change (x:ZMod p) = (y:ZMod p) at hxy
      rw [← hxy] at hz
      have h0 := hroot x hx
      have hp0 : (a:ZMod p)*(h:ZMod p)*(3*((x:ZMod p)+x+h)^2+(h:ZMod p)^2) = 0 := by
        dsimp [D] at h0
        push_cast at h0
        linear_combination h0
      rw [hz] at hp0
      simp only [ne_eq, OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add] at hp0
      have hh : (h:ZMod p) ≠ 0 := fun hz => hlead (by rw [hz,mul_zero])
      have ha : (a:ZMod p) ≠ 0 := fun hz => hlead (by rw [hz,mul_zero,zero_mul])
      exact (mul_ne_zero (mul_ne_zero ha hh) (pow_ne_zero _ hh)) hp0
    have hu : IsUnit (k:ZMod d) := by
      have hp0 := (ZMod.isUnit_intCast_iff_isCoprime k p).mp (isUnit_iff_ne_zero.mpr hk)
      apply (ZMod.isUnit_intCast_iff_isCoprime k d).mpr
      simpa [d] using (hp0.pow_left (m := s))
    have hmul : ((x:ZMod d)-(y:ZMod d))*(k:ZMod d)=0 := by
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp hy).2
      dsimp [D] at h1 h2
      dsimp [k]
      push_cast at h1 h2 ⊢
      linear_combination h1-h2
    have he : (x:ZMod d)=(y:ZMod d) := sub_eq_zero.mp (hu.mul_left_inj.mp (by simpa only [zero_mul] using hmul))
    have hx' := mem_range.mp (mem_filter.mp hx).1
    have hy' := mem_range.mp (mem_filter.mp hy).1
    simpa only [ZMod.val_natCast_of_lt hx',ZMod.val_natCast_of_lt hy'] using congrArg ZMod.val he
  exact bound_stationary_roots a h hlead S hroot hi

/-- A root class of the quartic-difference derivative lifts uniquely whenever 12ah is
invertible. Hence every even power p^(2s) gives uniform square-root cancellation. -/
theorem prime_even_bound {p : ℕ} [Fact p.Prime] (a h : ℤ) (s : ℕ) (hs : 0 < s)
    (hlead : (12:ZMod p)*(a:ZMod p)*(h:ZMod p) ≠ 0) :
    ‖completeCoeff a h (0:ZMod ((p^s)^2))‖ ≤ 2*((p^s:ℕ):ℝ) := by
  let d := p^s
  let S := (range d).filter fun r : ℕ => ((a*D h r:ℤ):ZMod d)=0
  have hbound := stationary_class_card a h s hs hlead
  rw [square_identity,norm_mul,Complex.norm_natCast]
  have hsum : ‖∑ r ∈ S,e ((a:ℝ)*(F h r:ℝ)/(d:ℝ)^2)‖ ≤ (S.card:ℝ) := by
    exact (norm_sum_le _ _).trans_eq (by simp [norm_e])
  exact (mul_le_mul_of_nonneg_left (hsum.trans (show (S.card:ℝ) ≤ 2 by exact_mod_cast hbound)) (Nat.cast_nonneg d)).trans_eq (by ring)

end KawadaWooley.CubicStationary
