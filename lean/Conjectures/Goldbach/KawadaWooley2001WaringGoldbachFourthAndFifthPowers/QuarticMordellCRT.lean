import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.CubicWeyl
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticWeylMajor

section
noncomputable section
namespace KawadaWooley.QuarticMordell
open Finset Polynomial
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.ExponentialSums
open scoped Classical

/-- The quartic binomial sum over the complete residue system. -/
def binomial {p : ℕ} [NeZero p] (a b : ZMod p) : ℂ :=
  ∑ x : ZMod p, ZMod.stdAddChar (a*x^4+b*x)

private def moments {p : ℕ} (v : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (v.1^4+v.2^4,v.1+v.2)

private def dot {p : ℕ} (k u : ZMod p × ZMod p) := k.1*u.1+k.2*u.2

private theorem fiber_bound {p : ℕ} [Fact p.Prime] (htwo : (2:ZMod p) ≠ 0)
    (t : ZMod p × ZMod p) : ((univ : Finset (ZMod p × ZMod p)).filter fun v => moments v=t).card ≤ 4 := by
  let s := t.2
  let F : (ZMod p)[X] := C (2:ZMod p)*X^4+C (-4*s)*X^3+C (6*s^2)*X^2+C (-4*s^3)*X+C (s^4-t.1)
  have he (x : ZMod p) : F.eval x = x^4+(s-x)^4-t.1 := by simp [F]; ring
  have hf : F ≠ 0 := by
    intro hz
    have h := congrArg (fun G : (ZMod p)[X] => G.coeff 4) hz
    simp only [F,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero,ite_true,ite_false,
      Nat.reduceEqDiff,add_zero] at h
    exact htwo h
  have hd : F.natDegree ≤ 4 := by dsimp [F]; compute_degree
  refine le_trans (Finset.card_le_card_of_injOn (fun v : ZMod p × ZMod p => v.1) (t := F.roots.toFinset) ?_ ?_)
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' F).trans hd))
  · intro v hv
    have h := (mem_filter.mp hv).2
    have hs : v.1+v.2=s := congrArg Prod.snd h
    have hx : v.1^4+v.2^4=t.1 := congrArg Prod.fst h
    have hs' : s-v.1=v.2 := by linear_combination -hs
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hf).mpr
    rw [Polynomial.IsRoot.def,he,hs',hx,sub_self]
  · intro u hu v hv h
    have hu' : u.1+u.2=t.2 := congrArg Prod.snd (mem_filter.mp hu).2
    have hv' : v.1+v.2=t.2 := congrArg Prod.snd (mem_filter.mp hv).2
    apply Prod.ext h
    change u.1=v.1 at h
    linear_combination hu'-hv'-h

private theorem binomial_sq {p : ℕ} [NeZero p] (k : ZMod p × ZMod p) :
    binomial k.1 k.2 ^ 2 = ∑ v : ZMod p × ZMod p, ZMod.stdAddChar (dot k (moments v)) := by
  rw [binomial,pow_two,sum_mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [← AddChar.map_add_eq_mul]
  congr 1
  dsimp [dot,moments]
  ring

private theorem orth {p : ℕ} [NeZero p] (u v : ZMod p × ZMod p) :
    ∑ k : ZMod p × ZMod p, ZMod.stdAddChar (dot k u-dot k v) =
    if v=u then (p:ℂ)^2 else 0 := by
  have he (s t : ZMod p) : dot (s,t) u-dot (s,t) v=s*(u.1-v.1)+t*(u.2-v.2) := by dsimp [dot]; ring
  rw [Fintype.sum_prod_type]
  simp_rw [he,AddChar.map_add_eq_mul,← Finset.mul_sum,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card,← Finset.sum_mul,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card]
  by_cases h₁ : v.1=u.1 <;> by_cases h₂ : v.2=u.2
  · simp [Prod.ext h₁ h₂,pow_two]
  · simp [sub_eq_zero,h₁,Ne.symm h₂,show v≠u from fun h => h₂ (congrArg Prod.snd h)]
  · simp [sub_eq_zero,h₂,Ne.symm h₁,show v≠u from fun h => h₁ (congrArg Prod.fst h)]
  · simp [sub_eq_zero,Ne.symm h₂,Ne.symm h₁,show v≠u from fun h => h₁ (congrArg Prod.fst h)]

/-- The sum of fourth powers over the entire pair of coefficients is at most four times
the fourth power of the field size. -/
theorem fourth_moment {p : ℕ} [Fact p.Prime] (htwo : (2:ZMod p) ≠ 0) :
    ∑ k : ZMod p × ZMod p, ‖binomial k.1 k.2‖^4 ≤ 4*(p:ℝ)^4 := by
  let T := fun u : ZMod p × ZMod p => ((univ : Finset (ZMod p × ZMod p)).filter fun v => moments v=moments u).card
  have he (k : ZMod p × ZMod p) : ((‖binomial k.1 k.2‖^4 : ℝ):ℂ) =
      ∑ u : ZMod p × ZMod p, ∑ v : ZMod p × ZMod p, ZMod.stdAddChar (dot k (moments u)-dot k (moments v)) := by
    rw [show 4=2*2 by decide,pow_mul,← norm_pow,hlWaring_vmv_norm_sq_eq_mul_star,binomial_sq,star_sum,sum_mul_sum]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    rw [show star (ZMod.stdAddChar (dot k (moments v))) = ZMod.stdAddChar (-(dot k (moments v))) from
      (AddChar.map_neg_eq_conj _ _).symm,← AddChar.map_add_eq_mul,sub_eq_add_neg]
  have hs : ((∑ k : ZMod p × ZMod p, ‖binomial k.1 k.2‖^4 : ℝ):ℂ) =
      (p:ℂ)^2 * ∑ u : ZMod p × ZMod p,(T u:ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [he]
    rw [sum_comm,Finset.mul_sum]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    simp_rw [orth]
    simp [T,sum_ite,mul_comm]
  have hs' : (∑ k : ZMod p × ZMod p, ‖binomial k.1 k.2‖^4) =
      (p:ℝ)^2 * ∑ u : ZMod p × ZMod p,(T u:ℝ) := by exact_mod_cast hs
  rw [hs']
  have ht (u : ZMod p × ZMod p) : (T u:ℝ) ≤ 4 := by exact_mod_cast fiber_bound htwo (moments u)
  calc
    _ ≤ (p:ℝ)^2 * ∑ _u : ZMod p × ZMod p, (4:ℝ) := by gcongr with u; exact ht u
    _ = _ := by simp [Fintype.card_prod,ZMod.card]; ring



private theorem dilation {p : ℕ} [Fact p.Prime] (a b u : ZMod p) (hu : u≠0) :
    binomial (a*u^4) (b*u) = binomial a b := by
  let E := (Units.mk0 u hu).mulLeft
  calc
    _ = ∑ x : ZMod p, ZMod.stdAddChar (a*(E x)^4+b*(E x)) := by
      apply sum_congr rfl
      intro x _
      change ZMod.stdAddChar (a*u^4*x^4+b*u*x) = ZMod.stdAddChar (a*(u*x)^4+b*(u*x))
      congr 1
      ring
    _ = _ := Equiv.sum_comp E (fun x : ZMod p => ZMod.stdAddChar (a*x^4+b*x))

private theorem orbit_bound {p : ℕ} [Fact p.Prime] (a b : ZMod p) (ha : a ≠ 0)
    (t : ZMod p × ZMod p) :
    (((univ : Finset (ZMod p)).erase 0).filter (fun u => (a*u^4,b*u)=t)).card ≤ 4 := by
  let F : (ZMod p)[X] := C a*X^4-C t.1
  have hf : F ≠ 0 := by
    intro hz
    have h := congrArg (fun G : (ZMod p)[X] => G.coeff 4) hz
    simp [F,ha] at h
  have hd : F.natDegree ≤ 4 := by dsimp [F]; compute_degree
  refine le_trans (Finset.card_le_card (show _ ⊆ F.roots.toFinset from ?_))
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' F).trans hd))
  intro u hu
  have hh : a*u^4=t.1 := congrArg Prod.fst (mem_filter.mp hu).2
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hf).mpr
  simp [Polynomial.IsRoot.def,F,hh]

/-- Dilation by all nonzero residues yields a uniform Mordell bound for all twists.
For the general method, see Todd Cochrane, Jeremy Coffelt and Christopher Pinner,
“A Further Refinement of Mordell’s Bound on Exponential Sums”, §3. The argument here
uses all pairs of field elements for the exponent pair (4,1). -/
theorem prime_binomial {p : ℕ} [Fact p.Prime] (a b : ZMod p) (ha : a≠0) :
    ‖binomial a b‖ ≤ 3*(p:ℝ)^(3/4:ℝ) := by
  have hp : p.Prime := Fact.out
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0<(p:ℝ) := by positivity
  have hp1 : 1≤(p:ℝ) := by linarith
  by_cases ht : (2:ZMod p) = 0
  · have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using ht)
    have hle := Nat.le_of_dvd (by decide : 0<2) hd
    have hn : ‖binomial a b‖ ≤ p := by
      calc
        _ ≤ ∑ x : ZMod p, ‖ZMod.stdAddChar (a*x^4+b*x)‖ := norm_sum_le _ _
        _ = _ := by simp [ZMod.card]
    have hr := Real.one_le_rpow hp1 (show (0:ℝ)≤3/4 by norm_num)
    have htwo : (p:ℝ) ≤ 2 := by exact_mod_cast hle
    linarith
  let D := (univ : Finset (ZMod p)).erase 0
  let f := fun u : ZMod p => (a*u^4,b*u)
  let w := fun t : ZMod p × ZMod p => ‖binomial t.1 t.2‖^4
  have hm : Set.MapsTo f D (univ : Finset (ZMod p × ZMod p)) := fun _ _ => mem_univ _
  have hc : (D.card:ℝ) = (p:ℝ)-1 := by
    simp [D,card_erase_of_mem,ZMod.card,Nat.cast_sub (show 1≤p from hp.pos)]
  have hs : ((p:ℝ)-1)*‖binomial a b‖^4 = ∑ u ∈ D,w (f u) := by
    rw [←hc]
    symm
    calc
      _ = ∑ _u ∈ D, ‖binomial a b‖^4 := by
        apply sum_congr rfl
        intro u hu
        dsimp [w,f]
        rw [dilation a b u (mem_erase.mp hu).1]
      _ = _ := by simp
  have htotal : ((p:ℝ)-1)*‖binomial a b‖^4 ≤ 4*∑ t : ZMod p × ZMod p, w t := by
    rw [hs,←sum_fiberwise_of_maps_to hm (fun u => w (f u)),Finset.mul_sum]
    apply sum_le_sum
    intro t _
    calc
      _ = ∑ _u ∈ D.filter (fun u => f u=t), w t := by
        apply sum_congr rfl
        intro u hu
        rw [(mem_filter.mp hu).2]
      _ = (((D.filter fun u => f u=t).card:ℕ):ℝ)*w t := by simp
      _ ≤ 4*w t := by
        apply mul_le_mul_of_nonneg_right _ (by dsimp [w]; positivity)
        exact_mod_cast orbit_bound a b ha t
  have hfour := fourth_moment ht
  change (∑ t : ZMod p × ZMod p,w t) ≤ _ at hfour
  have hs' : ‖binomial a b‖^4 ≤ 32*(p:ℝ)^3 := by
    apply le_of_mul_le_mul_left (a := (p:ℝ)-1) _ (by linarith)
    calc
      _ ≤ 4*(4*(p:ℝ)^4) := htotal.trans (by linarith)
      _ ≤ _ := by nlinarith only [mul_nonneg (pow_nonneg hpos.le 3) (sub_nonneg.mpr hp')]
  have hr : ((p:ℝ)^(3/4:ℝ))^4 = (p:ℝ)^3 := by
    rw [←Real.rpow_mul_natCast hpos.le]
    norm_num
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [mul_pow,hr]
  nlinarith only [hs',pow_nonneg hpos.le 3]

end KawadaWooley.QuarticMordell
end
end

section
noncomputable section
namespace KawadaWooley.QuarticMordell
open Finset QuarticMonomial AnalyticNumberTheory.ExponentialSums
open scoped Classical

private theorem bezout {m n : ℕ} (h : m.Coprime n) :
    (n:ℤ)*m.gcdB n+(m:ℤ)*m.gcdA n=1 := by
  have hh := Nat.gcd_eq_gcd_ab m n
  rw [h.gcd_eq_one] at hh
  simpa only [Nat.cast_one,add_comm] using hh.symm

theorem character_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (z : ZMod (m*n)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((m.gcdB n : ZMod m)*(ZMod.chineseRemainder h z).1)*
      ZMod.stdAddChar ((m.gcdA n : ZMod n)*(ZMod.chineseRemainder h z).2) := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective z
  simp only [map_intCast,Prod.fst_intCast,Prod.snd_intCast,← Int.cast_mul,ZMod.stdAddChar_coe,
    ←Complex.exp_add]
  congr 1
  push_cast
  have hm : (m:ℂ)≠0 := by exact_mod_cast NeZero.ne m
  have hn : (n:ℂ)≠0 := by exact_mod_cast NeZero.ne n
  have hb : (n:ℂ)*(m.gcdB n:ℂ)+(m:ℂ)*(m.gcdA n:ℂ)=1 := by exact_mod_cast bezout h
  field_simp
  linear_combination -(a:ℂ)*hb

def leftMap {m n : ℕ} (h : m.Coprime n) : ZMod (m*n) →+* ZMod m :=
  (RingHom.fst _ _).comp (ZMod.chineseRemainder h).toRingHom

def rightMap {m n : ℕ} (h : m.Coprime n) : ZMod (m*n) →+* ZMod n :=
  (RingHom.snd _ _).comp (ZMod.chineseRemainder h).toRingHom

/-- Multiplicativity of the complete quartic binomial under the Chinese remainder map. -/
theorem binomial_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (a b : ZMod (m*n)) :
    binomial a b =
      binomial ((m.gcdB n : ZMod m)*(ZMod.chineseRemainder h a).1)
        ((m.gcdB n : ZMod m)*(ZMod.chineseRemainder h b).1) *
      binomial ((m.gcdA n : ZMod n)*(ZMod.chineseRemainder h a).2)
        ((m.gcdA n : ZMod n)*(ZMod.chineseRemainder h b).2) := by
  let f := leftMap h
  let g := rightMap h
  let F := fun u : ZMod m × ZMod n =>
    ZMod.stdAddChar ((m.gcdB n : ZMod m)*f a*u.1^4+(m.gcdB n : ZMod m)*f b*u.1)*
    ZMod.stdAddChar ((m.gcdA n : ZMod n)*g a*u.2^4+(m.gcdA n : ZMod n)*g b*u.2)
  unfold binomial
  rw [sum_mul_sum]
  change _ = ∑ x : ZMod m, ∑ y : ZMod n,F (x,y)
  rw [←Fintype.sum_prod_type]
  apply Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv
  intro x
  rw [character_crt h]
  change ZMod.stdAddChar ((m.gcdB n:ZMod m)*f (a*x^4+b*x))*
    ZMod.stdAddChar ((m.gcdA n:ZMod n)*g (a*x^4+b*x)) =
    ZMod.stdAddChar ((m.gcdB n:ZMod m)*f a*(f x)^4+(m.gcdB n:ZMod m)*f b*f x)*
    ZMod.stdAddChar ((m.gcdA n:ZMod n)*g a*(g x)^4+(m.gcdA n:ZMod n)*g b*g x)
  simp only [map_add,map_mul,map_pow,mul_add,mul_assoc]

theorem unit_factors {m n : ℕ} (h : m.Coprime n) :
    IsUnit (m.gcdB n:ZMod m) ∧ IsUnit (m.gcdA n:ZMod n) := by
  have hm := congrArg (fun x : ℤ => (x:ZMod m)) (bezout h)
  have hn := congrArg (fun x : ℤ => (x:ZMod n)) (bezout h)
  push_cast at hm hn
  simp only [ZMod.natCast_self,zero_mul,add_zero,zero_add] at hm hn
  exact ⟨(isUnit_iff_exists_inv').mpr ⟨(n:ZMod m),hm⟩,(isUnit_iff_exists_inv').mpr ⟨(m:ZMod n),hn⟩⟩

/-- The squarefree extension of the prime estimate, with an explicit divisor loss. -/
theorem squarefree_binomial {q : ℕ} [hq : NeZero q] (hs : Squarefree q)
    (a b : ZMod q) (ha : IsUnit a) :
    ‖binomial a b‖ ≤ (q.divisors.card:ℝ)^2*(q:ℝ)^(3/4:ℝ) := by
  revert hq hs a b ha
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => intro hn; exact (NeZero.ne (0:ℕ) rfl).elim
  | one =>
    intro _ _ a b _
    simp [binomial]
  | prime_pow p e hp he =>
    intro hn hs a b ha
    have he' := ((Nat.squarefree_pow_iff hp.ne_one he.ne').mp hs).2
    have heq : p^e=p := by rw [he',pow_one]
    revert hn a b ha
    rw [heq]
    intro hn a b ha
    let _ : Fact p.Prime := ⟨hp⟩
    apply (prime_binomial a b ha.ne_zero).trans
    rw [hp.divisors]
    have hc : ({1,p}:Finset ℕ).card=2 := by simp [hp.ne_one.symm]
    rw [hc]
    gcongr
    norm_num
  | coprime m n hm hn h ih ih' =>
    intro _ hs a b ha
    let _ : NeZero m := ⟨by omega⟩
    let _ : NeZero n := ⟨by omega⟩
    obtain ⟨hu,hv⟩ := unit_factors h
    have hx : IsUnit (m.gcdB n*(ZMod.chineseRemainder h a).1) :=
      hu.mul (ha.map (leftMap h))
    have hy : IsUnit (m.gcdA n*(ZMod.chineseRemainder h a).2) :=
      hv.mul (ha.map (rightMap h))
    rw [binomial_crt h,norm_mul]
    apply (mul_le_mul (ih hs.of_mul_left _ _ hx) (ih' hs.of_mul_right _ _ hy) (norm_nonneg _) (by positivity)).trans_eq
    rw [h.card_divisors_mul,Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring

theorem coefficient_eq {q : ℕ} [NeZero q] (a : ℕ) (b : ZMod q) :
    coeff a b = binomial (a:ZMod q) (-b) := by
  rw [coeff,ZMod.dft_apply,binomial]
  apply sum_congr rfl
  intro x _
  simp only [phase,smul_eq_mul,←AddChar.map_add_eq_mul]
  congr 1
  ring

theorem squarefree_coefficient {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q] (a : ℕ) (b : ZMod q),
      Squarefree q → a.Coprime q → ‖coeff a b‖ ≤ C*(q:ℝ)^(3/4+ε) := by
  obtain ⟨C,hC,hd⟩ := card_divisors_le_rpow (show 0<ε/2 by positivity)
  refine ⟨C^2,by positivity,?_⟩
  intro q _ a b hs ha
  have hq := NeZero.pos q
  have hr : 0<(q:ℝ) := by exact_mod_cast hq
  rw [coefficient_eq]
  apply (squarefree_binomial hs _ _ ((ZMod.isUnit_iff_coprime a q).mpr ha)).trans
  calc
    _ ≤ (C*(q:ℝ)^(ε/2))^2*(q:ℝ)^(3/4:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hd q hq) _
    _ = C^2*((q:ℝ)^((ε/2)*2)*(q:ℝ)^(3/4:ℝ)) := by
      rw [mul_pow,←Real.rpow_mul_natCast hr.le _ 2]
      norm_num
      ring
    _ = _ := by rw [← Real.rpow_add hr]; congr 2; ring



private theorem residue_coefficient {q : ℕ} [NeZero q] (a b : ZMod q) :
    binomial a b = coeff a.val (-b) := by rw [coefficient_eq,ZMod.natCast_zmod_val,neg_neg]

/-- A coprime squarefree part saves a further eighth at arbitrary moduli. -/
theorem mixed_coefficient {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {m n : ℕ} [NeZero m] [NeZero n] (a : ℕ) (b : ZMod (m*n)),
      m.Coprime n → Squarefree m → a.Coprime (m*n) →
      ‖coeff a b‖ ≤ C*((m*n:ℕ):ℝ)^(3/4+ε)*(n:ℝ)^(1/8:ℝ) := by
  obtain ⟨A,hA,hfirst⟩ := squarefree_coefficient hε
  obtain ⟨B,hB,hsecond⟩ := coefficient_bound hε
  refine ⟨A*B,by positivity,?_⟩
  intro m n _ _ a b hc hs ha
  obtain ⟨hu,hv⟩ := unit_factors hc
  let x : ZMod m := (m.gcdB n:ZMod m)*(ZMod.chineseRemainder hc (a:ZMod (m*n))).1
  let y : ZMod n := (m.gcdA n:ZMod n)*(ZMod.chineseRemainder hc (a:ZMod (m*n))).2
  have hau : IsUnit (a:ZMod (m*n)) := (ZMod.isUnit_iff_coprime ..).mpr ha
  have hx : IsUnit x := hu.mul (hau.map (leftMap hc))
  have hy : IsUnit y := hv.mul (hau.map (rightMap hc))
  have hx' : x.val.Coprime m := (ZMod.isUnit_iff_coprime ..).mp (by simpa using hx)
  have hy' : y.val.Coprime n := (ZMod.isUnit_iff_coprime ..).mp (by simpa using hy)
  have hn : 0<(n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [coefficient_eq,binomial_crt hc,norm_mul]
  change ‖binomial x _‖ * ‖binomial y _‖ ≤ _
  rw [residue_coefficient x,residue_coefficient y]
  apply (mul_le_mul (hfirst x.val _ hs hx') (hsecond y.val _ hy') (norm_nonneg _) (by positivity)).trans_eq
  rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) hn.le,
    show (7/8+ε:ℝ)=(3/4+ε)+1/8 by ring,Real.rpow_add hn]
  ring

/-- Rational major-arc approximation with a power-saving remainder, uniform in the interval endpoints. -/
theorem local_squarefree_error {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (a A L : ℕ) (P β : ℝ),
      Squarefree q → a.Coprime q → 0 < P → ((A+L:ℕ):ℝ) ≤ 2*P → |β| *P^3*q ≤ 1/64 →
      ‖(∑ n ∈ Ioc A (A+L), e (((a:ℝ)/q+β)*(n:ℝ)^4)) -
        (q:ℂ)⁻¹ * completeExpSum q a 4 * (∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^4))‖ ≤
        C*(q:ℝ)^(3/4+ε) := by
  obtain ⟨C,hC,hcoef⟩ := squarefree_coefficient (half_pos hε)
  refine ⟨4*C*(1+(ε/2)⁻¹),by positivity,?_⟩
  intro q _ a A L P β hsq hcop hP hB hsmall
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have he := local_approximation a A L hP hB hsmall
    (fun b _ => hcoef a b hsq hcop) (mul_nonneg hC.le (Real.rpow_nonneg hq.le _))
  rw [constant_coefficient] at he
  apply he.trans
  have hl : 1+Real.log q ≤ (1+(ε/2)⁻¹)*(q:ℝ)^(ε/2) := by
    rw [add_mul,one_mul,mul_comm (ε/2)⁻¹,← div_eq_mul_inv]
    exact add_le_add (Real.one_le_rpow hq1 (half_pos hε).le) (Real.log_le_rpow_div hq.le (half_pos hε))
  calc
    _ ≤ 4*(C*(q:ℝ)^(3/4+ε/2))*((1+(ε/2)⁻¹)*(q:ℝ)^(ε/2)) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (4*C*(1+(ε/2)⁻¹))*((q:ℝ)^(3/4+ε/2)*(q:ℝ)^(ε/2)) := by ring
    _ = _ := by rw [← Real.rpow_add hq,show (3/4+ε/2)+ε/2 = 3/4+ε by ring]


end KawadaWooley.QuarticMordell
end
end
