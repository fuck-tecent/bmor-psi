import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.CubicWeyl
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.CubicStationary
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.VinogradovMeanValue
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMordellCRT
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMiddleWidth
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticArcCover
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticArcIntegral
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevBlocks
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticFourthStep

section
noncomputable section
namespace KawadaWooley.CubicMordell
open Finset Polynomial AnalyticNumberTheory.ExponentialSums
open scoped Classical

abbrev Triple (q : ℕ) := ZMod q × ZMod q × ZMod q

def poly {q : ℕ} (k : Triple q) (x : ZMod q) := k.1*x + k.2.1*x^2 + k.2.2*x^3

def complete {q : ℕ} [NeZero q] (k : Triple q) := ∑ x : ZMod q, ZMod.stdAddChar (poly k x)

private def moments {q : ℕ} (v : Triple q) : Triple q :=
  (v.1+v.2.1+v.2.2,v.1^2+v.2.1^2+v.2.2^2,v.1^3+v.2.1^3+v.2.2^3)

private def dot {q : ℕ} (k v : Triple q) := k.1*v.1+k.2.1*v.2.1+k.2.2*v.2.2

private theorem fiber_bound {p : ℕ} [Fact p.Prime] (h6 : (6:ZMod p)≠0) (t : Triple p) :
    ((univ : Finset (Triple p)).filter fun v => moments v=t).card ≤ 27 := by
  let F : (ZMod p)[X] := C (6:ZMod p)*X^3+C (-6*t.1)*X^2+C (3*(t.1^2-t.2.1))*X+
    C (-t.1^3+3*t.1*t.2.1-2*t.2.2)
  have hF : F≠0 := by
    intro hz
    have h := congrArg (fun G : (ZMod p)[X] => G.coeff 3) hz
    simp only [F,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero,ite_true,ite_false,
      Nat.reduceEqDiff,add_zero] at h
    exact h6 h
  have hd : F.natDegree≤3 := by dsimp [F]; compute_degree
  let R := F.roots.toFinset
  have hc : R.card≤3 := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' F).trans hd)
  have hm (x : ZMod p) (hx : F.eval x=0) : x∈R := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF).mpr hx)
  have hsub : (univ.filter fun v => moments v=t) ⊆ R ×ˢ (R ×ˢ R) := by
    intro v hv
    have ht := (mem_filter.mp hv).2
    rw [mem_product,mem_product]
    refine ⟨hm _ ?_,hm _ ?_,hm _ ?_⟩ <;> simp [F,←ht,moments] <;> ring
  apply (card_le_card hsub).trans
  rw [card_product,card_product]
  exact Nat.mul_le_mul hc (Nat.mul_le_mul hc hc)

private theorem complete_cube {p : ℕ} [NeZero p] (k : Triple p) :
    complete k ^ 3 = ∑ v : Triple p, ZMod.stdAddChar (dot k (moments v)) := by
  rw [complete,pow_succ,pow_two,mul_assoc,sum_mul_sum]
  simp only [Fintype.sum_prod_type,sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul]
  congr 1
  dsimp [dot,moments,poly]
  ring

private theorem orth {p : ℕ} [NeZero p] (u v : Triple p) :
    ∑ k : Triple p, ZMod.stdAddChar (dot k u-dot k v) =
    if v=u then (p:ℂ)^3 else 0 := by
  have he (s t w : ZMod p) : dot (s,t,w) u-dot (s,t,w) v =
      s*(u.1-v.1)+(t*(u.2.1-v.2.1)+w*(u.2.2-v.2.2)) := by dsimp [dot];ring
  simp only [Fintype.sum_prod_type]
  simp_rw [he,AddChar.map_add_eq_mul,← Finset.mul_sum]
  simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card,←Finset.sum_mul,
    sub_eq_zero]
  by_cases h : v=u
  · subst v
    simp [pow_succ,mul_assoc]
  · simp only [ite_eq_right h]
    split_ifs with h₁ h₂ h₃ <;> simp
    exact (h (Prod.ext h₁.symm (Prod.ext h₂.symm h₃.symm))).elim

/-- Sixth moment of the complete cubic sums over the full coefficient space.
Newton's first three power sums restrict each coordinate to three possibilities. -/
theorem sixth_moment {p : ℕ} [Fact p.Prime] (h6 : (6:ZMod p)≠0) :
    ∑ k : Triple p, ‖complete k‖^6 ≤ 27*(p:ℝ)^6 := by
  let T := fun u : Triple p => ((univ : Finset (Triple p)).filter fun v => moments v=moments u).card
  have he (k : Triple p) : ((‖complete k‖^6 : ℝ):ℂ) =
      ∑ u : Triple p, ∑ v : Triple p, ZMod.stdAddChar (dot k (moments u)-dot k (moments v)) := by
    rw [show 6=3*2 by decide,pow_mul,←norm_pow,hlWaring_vmv_norm_sq_eq_mul_star,complete_cube,star_sum,sum_mul_sum]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    rw [show star (ZMod.stdAddChar (dot k (moments v))) = ZMod.stdAddChar (-(dot k (moments v))) from
      (AddChar.map_neg_eq_conj _ _).symm,←AddChar.map_add_eq_mul,sub_eq_add_neg]
  have hs : ((∑ k : Triple p, ‖complete k‖^6 : ℝ):ℂ) =
      (p:ℂ)^3 * ∑ u : Triple p,(T u:ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [he]
    rw [sum_comm,Finset.mul_sum]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    simp_rw [orth]
    simp [T,sum_ite,mul_comm]
  have hs' : (∑ k : Triple p, ‖complete k‖^6) =
      (p:ℝ)^3 * ∑ u : Triple p,(T u:ℝ) := by exact_mod_cast hs
  rw [hs']
  have ht (u : Triple p) : (T u:ℝ) ≤ 27 := by exact_mod_cast fiber_bound h6 (moments u)
  calc
    _ ≤ (p:ℝ)^3 * ∑ _u : Triple p,(27:ℝ) := by gcongr with u; exact ht u
    _ = _ := by simp [Triple,Fintype.card_prod,ZMod.card];ring



private def affine {p : ℕ} (k : Triple p) (s : ZMod p × ZMod p) : Triple p :=
  (s.1*(k.1+2*k.2.1*s.2+3*k.2.2*s.2^2),
   s.1^2*(k.2.1+3*k.2.2*s.2),s.1^3*k.2.2)

private theorem affine_norm {p : ℕ} [Fact p.Prime] (k : Triple p)
    (s : ZMod p × ZMod p) (hs : s.1≠0) : ‖complete (affine k s)‖ = ‖complete k‖ := by
  let E := (Units.mk0 s.1 hs).mulLeft.trans (Equiv.addRight s.2)
  have hphase (x : ZMod p) : poly (affine k s) x+poly k s.2=poly k (E x) := by
    change poly (affine k s) x+poly k s.2=poly k (s.1*x+s.2)
    dsimp [affine,poly]
    ring
  have he : complete (affine k s)*ZMod.stdAddChar (poly k s.2)=complete k := by
    calc
      _ = ∑ x : ZMod p, ZMod.stdAddChar (poly k (E x)) := by
        rw [complete,sum_mul]
        apply sum_congr rfl
        intro x _
        rw [←AddChar.map_add_eq_mul,hphase]
      _ = _ := Equiv.sum_comp E (fun x : ZMod p => ZMod.stdAddChar (poly k x))
  simpa only [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one] using congrArg norm he

private def transforms (p : ℕ) [NeZero p] :=
  ((univ : Finset (ZMod p)).erase 0) ×ˢ (univ : Finset (ZMod p))

private theorem orbit_bound {p : ℕ} [Fact p.Prime] (h3 : (3:ZMod p)≠0)
    (k : Triple p) (hk : k.2.2≠0) (t : Triple p) :
    ((transforms p).filter fun s => affine k s=t).card ≤ 3 := by
  let F : (ZMod p)[X] := C k.2.2*X^3-C t.2.2
  have hF : F≠0 := by
    intro hz
    have h := congrArg (fun G : (ZMod p)[X] => G.coeff 3) hz
    simp [F,hk] at h
  have hd : F.natDegree≤3 := by dsimp [F];compute_degree
  refine le_trans (card_le_card_of_injOn (fun s : ZMod p × ZMod p => s.1) (t := F.roots.toFinset) ?_ ?_)
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' F).trans hd))
  · intro s hs
    have ht : s.1^3*k.2.2=t.2.2 := congrArg (fun v : Triple p => v.2.2) (mem_filter.mp hs).2
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hF).mpr
    simp [Polynomial.IsRoot.def,F,mul_comm k.2.2,ht]
  · intro u hu v hv huv
    have hneq : u.1≠0 := (mem_erase.mp (mem_product.mp (mem_filter.mp hu).1).1).1
    have h' := congrArg (fun t : Triple p => t.2.1) ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    change u.1^2*(k.2.1+3*k.2.2*u.2)=v.1^2*(k.2.1+3*k.2.2*v.2) at h'
    change u.1=v.1 at huv
    rw [←huv] at h'
    apply Prod.ext huv
    exact mul_left_cancel₀ (mul_ne_zero h3 hk) (add_left_cancel (mul_left_cancel₀ (pow_ne_zero _ hneq) h'))

/-- The elementary cubic Mordell bound by affine changes of variable and the sixth moment.
See L. J. Mordell, “On a sum analogous to a Gauss's sum”, Quarterly Journal of
Mathematics, Oxford Series 3 (1932), 161–167, for the classical estimate. -/
theorem prime_complete {p : ℕ} [Fact p.Prime] (k : Triple p) (hk : k.2.2≠0) :
    ‖complete k‖ ≤ 6*(p:ℝ)^(2/3:ℝ) := by
  have hp : p.Prime := Fact.out
  have hp' : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hpos : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  by_cases h6 : (6:ZMod p)=0
  · have hd : p∣6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using h6)
    have hs : (p:ℝ)≤6 := by exact_mod_cast Nat.le_of_dvd (by decide : 0<6) hd
    have hn : ‖complete k‖≤p :=
      (norm_sum_le _ _).trans_eq (by simp [ZMod.card] : (∑ x : ZMod p, ‖ZMod.stdAddChar (poly k x)‖) = (p:ℝ))
    have hx := Real.one_le_rpow (by linarith : 1≤(p:ℝ)) (by norm_num : (0:ℝ)≤2/3)
    linarith
  have h3 : (3:ZMod p)≠0 := fun he => h6 (by linear_combination 2*he)
  let D := transforms p
  let w := fun t : Triple p => ‖complete t‖^6
  have hm : Set.MapsTo (affine k) D (univ : Finset (Triple p)) := fun _ _ => mem_univ _
  have hc : (D.card:ℝ)=((p:ℝ)-1)*p := by
    simp [D,transforms,card_erase_of_mem,ZMod.card,Nat.cast_sub (show 1≤p from hp.pos)]
  have hs : ((p:ℝ)-1)*p*‖complete k‖^6=∑ s ∈ D,w (affine k s) := by
    rw [←hc]
    symm
    calc
      _ = ∑ _s ∈ D,‖complete k‖^6 := by
        apply sum_congr rfl
        intro s hs
        dsimp [w]
        rw [affine_norm k s (mem_erase.mp (mem_product.mp hs).1).1]
      _ = _ := by simp
  have ht : ((p:ℝ)-1)*p*‖complete k‖^6 ≤ 3*∑ t : Triple p,w t := by
    rw [hs,←sum_fiberwise_of_maps_to hm (fun s => w (affine k s)),Finset.mul_sum]
    apply sum_le_sum
    intro t _
    calc
      _ = ∑ _s ∈ D.filter (fun s => affine k s=t),w t := by
        apply sum_congr rfl
        intro s hs
        rw [(mem_filter.mp hs).2]
      _ = (((D.filter fun s => affine k s=t).card:ℕ):ℝ)*w t := by simp
      _ ≤ 3*w t := by
        apply mul_le_mul_of_nonneg_right _ (by dsimp [w]; positivity)
        exact_mod_cast orbit_bound h3 k hk t
  have h6m := sixth_moment h6
  change (∑ t : Triple p,w t) ≤ _ at h6m
  have hpow : ‖complete k‖^6 ≤ 162*(p:ℝ)^4 := by
    apply le_of_mul_le_mul_left (a := ((p:ℝ)-1)*p) _ (by exact mul_pos (by linarith) hpos)
    calc
      _ ≤ 3*(27*(p:ℝ)^6) := ht.trans (by linarith)
      _ ≤ _ := by nlinarith only [mul_nonneg (pow_nonneg hpos.le 5) (sub_nonneg.mpr hp')]
  have hr : ((p:ℝ)^(2/3:ℝ))^6=(p:ℝ)^4 := by rw [←Real.rpow_mul_natCast hpos.le];norm_num
  apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
  rw [mul_pow,hr]
  nlinarith only [hpow,pow_nonneg hpos.le 4]

end KawadaWooley.CubicMordell
end
end

section
noncomputable section
open Finset
open AnalyticNumberTheory.ExponentialSums
open KawadaWooley.CubicStationary KawadaWooley.QuarticCompletion

namespace KawadaWooley.CubicOdd

private theorem split_blocks {m : ℕ} (hm : 0 < m) (d : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ range (m*d), f n) = ∑ r ∈ range m, ∑ u ∈ range d, f (r+m*u) := by
  rw [← sum_product (f := fun z : ℕ × ℕ => f (z.1+m*z.2))]
  apply sum_bij' (fun n _ => (HMod.hMod n m,n/m)) (fun z _ => z.1+m*z.2)
  · intro n hn
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr
      (by simpa [mul_comm] using mem_range.mp hn))⟩
  · intro z hz
    have hr := mem_range.mp (mem_product.mp hz).1
    have hu := mem_range.mp (mem_product.mp hz).2
    apply mem_range.mpr
    have hc := Nat.mul_le_mul_left m (show z.2+1≤d by omega)
    nlinarith only [hc,hr]
  · intro n _; exact Nat.mod_add_div n m
  · intro z hz
    have hr := mem_range.mp (mem_product.mp hz).1
    ext
    · simp [Nat.mod_eq_of_lt hr]
    · simp [Nat.add_mul_div_left,hm,Nat.div_eq_of_lt hr]
  · intro n _; rw [Nat.mod_add_div]

private def Q (a h : ℤ) (p d : ℕ) (n : ℕ) : ℂ := e ((a:ℝ)*(F h n:ℝ)/((p:ℝ)*d^2))
private def A (a h x : ℤ) := 6*a*h*(2*x+h)

private theorem first_block (a h : ℤ) {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (r u : ℕ) :
    Q a h p d (r+(d*p)*u) = Q a h p d r*e (((a*D h r:ℤ):ℝ)*(u:ℝ)/d) := by
  let z : ℤ := (p:ℤ)*(u:ℤ)^2*(A a h r+4*a*h*(d*p)*u)
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : (a:ℝ)*(F h (↑(r+(d*p)*u:ℕ)):ℝ)/((p:ℝ)*d^2) = (z:ℝ)+
      ((a:ℝ)*(F h r:ℝ)/((p:ℝ)*d^2)+((a*D h r:ℤ):ℝ)*(u:ℝ)/d) := by
    dsimp [z,A,D,F]
    push_cast
    field_simp
    ring
  unfold Q
  rw [he,e_add,e_intCast,one_mul,e_add]

theorem first_stationary_split (a h : ℤ) {p d : ℕ} [NeZero p] [NeZero d] :
    completeCoeff a h (0:ZMod (p*d^2)) = (d:ℂ)*∑ r ∈ (range (d*p)).filter
      (fun r : ℕ => ((a*D h r:ℤ):ZMod d)=0), Q a h p d r := by
  have hp := NeZero.pos p
  have hd := NeZero.pos d
  rw [completeCoeff,ZMod.dft_apply_zero,range_residues]
  have he (n : ℕ) : rationalPhase (q := p*d^2) a h n = Q a h p d n := by
    rw [phase_integer,Nat.cast_mul,Nat.cast_pow]; rfl
  simp_rw [he]
  rw [show p*d^2 = (d*p)*d by ring,split_blocks (Nat.mul_pos hd hp)]
  simp_rw [first_block a h hp hd,← mul_sum,linear_complete]
  rw [Finset.mul_sum,Finset.sum_filter]
  apply sum_congr rfl
  intro r _
  split_ifs <;> simp [mul_comm]

private theorem stationary_character {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (hpd : p ∣ d)
    (a h : ℤ) (x y : ℕ) (c : ℤ) (hc : a*D h x = d*c) :
    Q a h p d (x+d*y) = Q a h p d x*e (((A a h x:ℤ):ℝ)*(y:ℝ)^2/p+(c:ℝ)*y/p) := by
  obtain ⟨t,ht⟩ := hpd
  let z : ℤ := 4*a*h*t*(y:ℤ)^3
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc' : (a:ℝ)*(D h x:ℝ)=(d:ℝ)*c := by exact_mod_cast hc
  have ht' : (d:ℝ)=(p:ℝ)*t := by exact_mod_cast ht
  have he : (a:ℝ)*(F h (↑(x+d*y:ℕ)):ℝ)/((p:ℝ)*d^2) = (z:ℝ)+
    ((a:ℝ)*(F h x:ℝ)/((p:ℝ)*d^2)+(((A a h x:ℤ):ℝ)*(y:ℝ)^2/p+(c:ℝ)*y/p)) := by
    dsimp [F,A,z,D] at *
    push_cast at hc' ⊢
    field_simp
    linear_combination (d:ℝ)*(y:ℝ)*hc' + 4*(a:ℝ)*(h:ℝ)*(d:ℝ)^2*(y:ℝ)^3*ht'
  unfold Q
  rw [he,e_add,e_intCast,one_mul,e_add]

private theorem char_to_mod {p : ℕ} [NeZero p] (u v : ℤ) (y : ℕ) :
    e ((u:ℝ)*(y:ℝ)^2/p+(v:ℝ)*y/p) = ZMod.stdAddChar ((u:ZMod p)*(y:ZMod p)^2+(v:ZMod p)*(y:ZMod p)) := by
  rw [show (u:ZMod p)*(y:ZMod p)^2+(v:ZMod p)*(y:ZMod p) =
      (((u*(y:ℤ)^2+v*y):ℤ):ZMod p) by push_cast; ring,ZMod.stdAddChar_coe]
  unfold e
  congr 1
  push_cast
  ring

private theorem quadratic_gauss {p : ℕ} [Fact p.Prime] (u v : ℤ) (hu : (u:ZMod p)≠0) (h2 : (2:ZMod p)≠0) :
    ‖∑ y ∈ range p,e ((u:ℝ)*(y:ℝ)^2/p+(v:ℝ)*y/p)‖ ≤ Real.sqrt (2*(p:ℝ)) := by
  let t := (v:ZMod p)/(2*(u:ZMod p))
  let f := fun x : ZMod p => ZMod.stdAddChar ((u:ZMod p)*x^2)
  have he (x : ZMod p) : ZMod.stdAddChar ((u:ZMod p)*x^2+(v:ZMod p)*x) =
      ZMod.stdAddChar (-(u:ZMod p)*t^2)*f (x+t) := by
    dsimp only [f]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    dsimp [t]
    field_simp
    ring
  simp_rw [char_to_mod]
  rw [← range_residues (fun x : ZMod p => ZMod.stdAddChar ((u:ZMod p)*x^2+(v:ZMod p)*x))]
  simp_rw [he]
  have hshift : (∑ x : ZMod p,f (x+t)) = ∑ x : ZMod p,f x := Equiv.sum_comp (Equiv.addRight t) f
  rw [← Finset.mul_sum,hshift,norm_mul]
  have hnorm : ‖ZMod.stdAddChar (-(u:ZMod p)*t^2)‖ = 1 := by simp
  rw [hnorm,one_mul]
  have hc : ((u:ZMod p).val).Coprime p := Nat.Coprime.symm ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hd =>
    hu (by rw [← ZMod.natCast_zmod_val (u:ZMod p), ZMod.natCast_eq_zero_iff]; exact hd))
  have h := completeExpSum_quadratic_bound (Fact.out : p.Prime).pos hc
  -- Both residue sums use the standard additive character.
  have hsum : completeExpSum p (u:ZMod p).val 2 = ∑ x : ZMod p, f x := by
    unfold completeExpSum
    rw [range_residues f]
    apply sum_congr rfl
    intro n _
    dsimp [f]
    rw [show (u:ZMod p)*(n:ZMod p)^2 = ((((u:ZMod p).val:ℤ)*(n:ℤ)^2:ℤ):ZMod p) by simp,ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring
  rwa [← hsum]


/-- Uniform square-root cancellation for the untwisted coefficient at every odd prime-power
exponent at least three, under the simple-stationary-root condition. -/
theorem prime_odd_bound {p : ℕ} [Fact p.Prime] (a h : ℤ) (s : ℕ) (hs : 0 < s)
    (hlead : (12:ZMod p)*(a:ZMod p)*(h:ZMod p) ≠ 0) :
    ‖completeCoeff a h (0:ZMod (p*(p^s)^2))‖ ≤ 2*((p^s:ℕ):ℝ)*Real.sqrt (2*(p:ℝ)) := by
  let d := p^s
  have hp : p.Prime := Fact.out
  have hd : 0 < d := pow_pos hp.pos _
  have hpd : p ∣ d := dvd_pow_self _ hs.ne'
  let _ : NeZero d := ⟨hd.ne'⟩
  let R := fun r : ℕ => ((a*D h r:ℤ):ZMod d)=0
  have he (x y : ℕ) : R (x+d*y) ↔ R x := by simp [R,D]
  let S := (range d).filter R
  have hcard : S.card ≤ 2 := stationary_class_card a h s hs hlead
  have hinner (x : ℕ) (hx : x ∈ S) :
      ‖∑ y ∈ range p,Q a h p d (x+d*y)‖ ≤ Real.sqrt (2*(p:ℝ)) := by
    have hdx := (mem_filter.mp hx).2
    obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a*D h x) d).mp hdx
    let π := ZMod.castHom hpd (ZMod p)
    have h0 : ((a*D h x:ℤ):ZMod p)=0 := by
      have hy := congrArg π hdx
      simpa only [map_intCast,map_zero] using hy
    have hA : ((A a h x:ℤ):ZMod p) ≠ 0 := by
      have h6 : (6:ZMod p)*(a:ZMod p)*(h:ZMod p)≠0 := by
        intro hz
        apply hlead
        linear_combination 2*hz
      have hu : (2:ZMod p)*x+h≠0 := by
        intro hz
        have hv : (a:ZMod p)*(h:ZMod p)*(3*(2*(x:ZMod p)+h)^2+(h:ZMod p)^2) = 0 := by
          dsimp [D] at h0
          push_cast at h0
          linear_combination h0
        rw [hz] at hv
        simp only [zero_pow (by decide : 2≠0),mul_zero,zero_add] at hv
        have hh : (h:ZMod p) ≠ 0 := fun hx => hlead (by rw [hx,mul_zero])
        have ha : (a:ZMod p) ≠ 0 := fun hx => hlead (by rw [hx,mul_zero,zero_mul])
        exact (mul_ne_zero (mul_ne_zero ha hh) (pow_ne_zero _ hh)) hv
      simpa only [A,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_ofNat] using mul_ne_zero h6 hu
    have h2 : (2:ZMod p)≠0 := by
      intro hz
      apply hlead
      linear_combination 6*(a:ZMod p)*(h:ZMod p)*hz
    simp_rw [stationary_character hp.pos hd hpd a h x _ c hc]
    rw [← Finset.mul_sum,norm_mul]
    have hQ : ‖Q a h p d x‖=1 := norm_e _
    rw [hQ,one_mul]
    exact quadratic_gauss _ _ hA h2
  have hj : (∑ r ∈ (range (d*p)).filter R,Q a h p d r) = ∑ x ∈ S, ∑ y ∈ range p,Q a h p d (x+d*y) := by
    rw [sum_filter,split_blocks hd p,Finset.sum_filter]
    apply sum_congr rfl
    intro x _
    change (∑ y ∈ range p, if R (x+d*y) then Q a h p d (x+d*y) else 0) = (if R x then (∑ y ∈ range p, Q a h p d (x+d*y)) else 0)
    simp_rw [he]
    by_cases hx : R x <;> simp [hx]
  rw [first_stationary_split]
  change ‖(d:ℂ)*∑ r ∈ (range (d*p)).filter R,Q a h p d r‖ ≤ _
  rw [hj,norm_mul,Complex.norm_natCast]
  have ht := (norm_sum_le S (fun x => ∑ y ∈ range p,Q a h p d (x+d*y))).trans (sum_le_sum hinner)
  rw [sum_const,nsmul_eq_mul] at ht
  have hc' : (S.card:ℝ) ≤ 2 := by exact_mod_cast hcard
  exact (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_right hc' (Real.sqrt_nonneg _))) (Nat.cast_nonneg d)).trans_eq (by dsimp [d]; ring)

end KawadaWooley.CubicOdd
end
end

section
noncomputable section
namespace KawadaWooley.CubicMordell
open Finset CubicStationary
open scoped Classical

def natPhase {q : ℕ} [NeZero q] (a h : ℤ) (n : ℕ) :=
  ZMod.stdAddChar ((a:ZMod q)*(((n:ZMod q)+(h:ZMod q))^4-(n:ZMod q)^4))

def shiftRange (q : ℕ) [NeZero q] (a h : ℤ) :=
  ∑ n ∈ range q,natPhase (q := q) a h n

private theorem sum_blocks {m : ℕ} (d : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ range (m*d),f n)=∑ r ∈ range m,∑ j ∈ range d,f (r+m*j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [add_comm]

private theorem scale_char {q p M : ℕ} [NeZero q] [NeZero p] (hq : q=M*p) (z : ℤ) :
    ZMod.stdAddChar ((M:ZMod q)*(z:ZMod q))=ZMod.stdAddChar (z:ZMod p) := by
  rw [← Int.cast_natCast M,←Int.cast_mul,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hm : M≠0 := fun h => NeZero.ne q (by simpa [h] using hq)
  have hm' : (M:ℂ)≠0 := by exact_mod_cast hm
  rw [hq,Nat.cast_mul]
  field_simp

private theorem translate_phase {q p T d : ℕ} [NeZero q] [NeZero p]
    (hq : q=T*(p*d)) (hT : q∣T^2) (a h c : ℤ) (r j : ℕ) (hD : a*D h r=d*c) :
    natPhase (q := q) a h (r+T*j)=natPhase (q := q) a h r*ZMod.stdAddChar ((j:ZMod p)*(c:ZMod p)) := by
  have hchar := scale_char (q := q) (p := p) (M := T*d) (by rw [hq];ring) ((j:ℤ)*c)
  push_cast at hchar
  rw [←hchar, natPhase,natPhase,← AddChar.map_add_eq_mul]
  congr 1
  have hsq : (T:ZMod q)^2=0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff ..).mpr hT
  have hz : (a:ZMod q)*(12*(h:ZMod q)*(r:ZMod q)^2+12*(h:ZMod q)^2*(r:ZMod q)+4*(h:ZMod q)^3)=(d:ZMod q)*(c:ZMod q) := by
    have hh := congrArg (fun x : ℤ => (x:ZMod q)) hD
    simpa [D] using hh
  push_cast
  linear_combination (T:ZMod q)*j*hz +
    ((a:ZMod q)*(6*h*(2*(r:ZMod q)+(h:ZMod q))*(j:ZMod q)^2+4*(h:ZMod q)*(T:ZMod q)*(j:ZMod q)^3))*hsq

/-- Cancellation of every residue class whose first derivative has valuation exactly
that of d. The linear prime-modulus sums vanish before absolute values are taken. -/
theorem stationary_restrict {q p T d : ℕ} [NeZero q] [NeZero p]
    (hq : q=T*(p*d)) (hT : q∣T^2) (a h : ℤ) (S : ℕ → Prop) [DecidablePred S]
    (hS : ∀ r j : ℕ,S (r+T*j) ↔ S r)
    (hD : ∀ r : ℕ, ¬S r → ∃ c : ℤ,a*D h r=d*c ∧ (c:ZMod p)≠0) :
    shiftRange q a h=∑ n ∈ range q,if S n then natPhase (q := q) a h n else 0 := by
  unfold shiftRange
  conv_lhs => arg 1; rw [hq]
  conv_rhs => arg 1; rw [hq]
  rw [sum_blocks (p*d),sum_blocks (p*d)]
  apply sum_congr rfl
  intro r _
  by_cases hr : S r
  · apply sum_congr rfl
    intro j _
    rw [ite_eq_left ((hS r j).mpr hr)]
  · have hh (j : ℕ) : ¬S (r+T*j) := fun h => hr ((hS r j).mp h)
    simp only [hh,ite_false,sum_const_zero]
    obtain ⟨c,hc,huc⟩ := hD r hr
    simp_rw [translate_phase hq hT a h c r _ hc]
    rw [←mul_sum,sum_blocks d]
    have hchar : (∑ j ∈ range p,ZMod.stdAddChar ((j:ZMod p)*(c:ZMod p)))=0 := by
      rw [←range_residues (fun j : ZMod p => ZMod.stdAddChar (j*(c:ZMod p)))]
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
      simp [huc]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,sum_const,card_range,nsmul_eq_mul]
    rw [←mul_sum,hchar,mul_zero,mul_zero]

private theorem phase_scaled {p q : ℕ} [NeZero p] [NeZero q] [NeZero (p^4*q)] (a h : ℤ) (u : ℕ) :
    natPhase (q := p^4*q) a ((p:ℤ)*h) (p*u)=natPhase (q := q) a h u := by
  unfold natPhase
  have hh := scale_char (q := p^4*q) (p := q) (M := p^4) rfl (a*((u+h)^4-(u:ℤ)^4))
  push_cast at hh
  rw [←hh]
  congr 1
  push_cast
  ring

/-- The contribution from multiples of p recurses without a loss at the quartic scale. -/
theorem multiples_reduction {p q : ℕ} [NeZero p] [NeZero q] (a h : ℤ) :
    (∑ n ∈ range (p^4*q),if p∣n then natPhase (q := p^4*q) a ((p:ℤ)*h) n else 0) =
    (p:ℂ)^3*shiftRange q a h := by
  have hp := NeZero.pos p
  conv_lhs => arg 1; rw [show p^4*q=p*(q*p^3) by ring]
  rw [sum_blocks (q*p^3)]
  have hh (r : ℕ) (hr : r∈range p) (u : ℕ) : p∣r+p*u ↔ r=0 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    simp [Nat.add_mod,Nat.mod_eq_of_lt (mem_range.mp hr)]
  calc
    _ = ∑ r ∈ range p,if r=0 then ∑ u ∈ range (q*p^3),natPhase (q := q) a h u else 0 := by
      apply sum_congr rfl
      intro r hr
      by_cases hz : r=0
      · subst r
        simp [phase_scaled]
      · simp [hh r hr,hz]
    _ = ∑ u ∈ range (q*p^3),natPhase (q := q) a h u := by simp [hp]
    _ = _ := by
      rw [sum_blocks (p^3)]
      simp only [natPhase,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,
        sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,←mul_sum,shiftRange]

end KawadaWooley.CubicMordell
end
end

section
noncomputable section
namespace KawadaWooley.CubicMordell
open Finset CubicStationary
open scoped Classical

private theorem four_zero : (4:ZMod 2)=0 := by decide

private theorem two_nonvanishing : ∀ v y : ZMod 2, v≠0 → 3*y^2+3*v*y+v^2≠0 := by decide

private theorem three_nonvanishing : ∀ v y : ZMod 3, v≠0 → 12*v*y^2+12*v^2*y+4*v^3≠0 := by decide

private theorem restricted_transport {q n p : ℕ} [NeZero q] [NeZero n] (hq : q=n) (a h : ℤ) :
    (∑ j ∈ range q,if p∣j then natPhase (q := q) a h j else 0) =
      ∑ j ∈ range n,if p∣j then natPhase (q := n) a h j else 0 := by subst n;rfl

private theorem period_data {p k v : ℕ} (hk : 2*v+2≤k) :
    p^k=p^(k-v-1)*(p*p^v) ∧ p^k∣(p^(k-v-1))^2 ∧ p∣p^(k-v-1) := by
  have ht : 0<k-v-1 := by omega
  refine ⟨?_,?_,dvd_pow_self _ ht.ne'⟩
  · rw [←pow_succ',←pow_add]
    congr 1
    omega
  · rw [←pow_mul]
    exact pow_dvd_pow _ (by omega)

theorem split_twelve {p : ℕ} (hp : p.Prime) :
    ∃ s L : ℕ,s≤2 ∧ 12=p^s*L ∧ ¬p∣L ∧ (s≤1 ∨ p=2) ∧ (5≤p → s=0) := by
  by_cases h2 : p=2
  · subst p
    exact ⟨2,3,by decide,by decide,by decide,Or.inr rfl,by omega⟩
  by_cases h3 : p=3
  · subst p
    exact ⟨1,4,by decide,by decide,by decide,Or.inl le_rfl,by omega⟩
  have h12 : ¬p∣12 := by
    rw [show 12=2*(2*3) by decide,hp.dvd_mul,hp.dvd_mul]
    simp [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr h2,
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).not.mpr h3]
  exact ⟨0,12,by decide,by simp,h12,Or.inl (by decide),fun _ => rfl⟩

/-- Exact singular-class recursion for a shift divisible by the prime. -/
theorem singular_step {p k r s L : ℕ} [Fact p.Prime] (a u : ℤ)
    (ha : (a:ZMod p)≠0) (hu : (u:ZMod p)≠0) (hr : 0<r) (hs : s≤2)
    (h12 : 12=p^s*L) (hL : ¬p∣L) (hs' : s≤1 ∨ p=2)
    (hk4 : 4≤k) (hk : 2*(r+s)+2≤k) :
    shiftRange (p^k) a ((p:ℤ)^r*u) =
      (p:ℂ)^3 * shiftRange (p^(k-4)) a ((p:ℤ)^(r-1)*u) := by
  let h := (p:ℤ)^r*u
  have hH : (h:ZMod p)=0 := by simp [h,hr.ne']
  have hs2 : s≤2*r := by omega
  have hpow : (p:ℤ)^(2*r)=(p:ℤ)^s*(p:ℤ)^(2*r-s) := by rw [←pow_add];congr 1;omega
  have hh2 : h^2=(p:ℤ)^s*(p:ℤ)^(2*r-s)*u^2 := by
    dsimp [h]
    rw [mul_pow,←pow_mul,show r*2=2*r by omega,hpow]
  have h12' : (12:ℤ)=(p:ℤ)^s*L := by exact_mod_cast h12
  have hrem : (4:ZMod p)*(p:ZMod p)^(2*r-s)=0 := by
    rcases hs' with hs1|rfl
    · simp [show 2*r-s≠0 by omega]
    · rw [four_zero,zero_mul]
  obtain ⟨hQ,hT,hpT⟩ := period_data (p := p) hk
  have hres := stationary_restrict hQ hT a h (fun n => p∣n) (by
    intro x j
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpT _)).symm) (by
    intro x hx
    let c := a*u*((L:ℤ)*x*(x+h)+4*(p:ℤ)^(2*r-s)*u^2)
    refine ⟨c,?_,?_⟩
    · push_cast
      calc
        _ = a*(12*h*x*(x+h)+4*h*h^2) := by dsimp [D];ring
        _ = _ := by rw [h12',hh2];dsimp [c,h];rw [pow_add];ring
    · have hxc : (x:ZMod p)≠0 := fun hz => hx ((ZMod.natCast_eq_zero_iff ..).mp hz)
      have hLc : (L:ZMod p)≠0 := fun hz => hL ((ZMod.natCast_eq_zero_iff ..).mp hz)
      dsimp [c]
      push_cast
      rw [hH,add_zero,hrem,zero_mul,add_zero]
      exact mul_ne_zero (mul_ne_zero ha hu) (mul_ne_zero (mul_ne_zero hLc hxc) hxc))
  have hred := multiples_reduction (p := p) (q := p^(k-4)) a ((p:ℤ)^(r-1)*u)
  have hQ' : p^4*p^(k-4)=p^k := by rw [←pow_add];congr 1;omega
  have hh : (p:ℤ)*((p:ℤ)^(r-1)*u)=h := by dsimp [h];rw [←mul_assoc,←pow_succ'];congr 2;omega
  rw [hh] at hred
  exact (hres.trans (restricted_transport hQ'.symm a h)).trans hred



/-- At 2 and 3 the unit-shift derivative has fixed valuation, so all classes cancel
once the prime power exceeds the exceptional initial powers. -/
theorem small_prime_vanishing {p k : ℕ} [Fact p.Prime] (hp : p=2 ∨ p=3) (hk : 8≤k)
    (a h : ℤ) (ha : (a:ZMod p)≠0) (hh : (h:ZMod p)≠0) : shiftRange (p^k) a h=0 := by
  rcases hp with rfl|rfl
  · obtain ⟨hQ,hT,_⟩ := period_data (p := 2) (v := 2) (k := k) (by omega)
    have ht := stationary_restrict hQ hT a h (fun _ => False) (fun _ _ => Iff.rfl) (by
      intro x _
      let c := a*h*(3*(x:ℤ)^2+3*h*x+h^2)
      refine ⟨c,by dsimp [D,c];ring,?_⟩
      dsimp [c]
      push_cast
      exact mul_ne_zero (mul_ne_zero ha hh) (two_nonvanishing _ _ hh))
    simpa using ht
  · obtain ⟨hQ,hT,_⟩ := period_data (p := 3) (v := 0) (k := k) (by omega)
    have ht := stationary_restrict hQ hT a h (fun _ => False) (fun _ _ => Iff.rfl) (by
      intro x _
      refine ⟨a*D h x,by simp,?_⟩
      simp only [D,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
      exact mul_ne_zero ha (three_nonvanishing _ _ hh))
    simpa using ht

end KawadaWooley.CubicMordell
end
end

section
noncomputable section
namespace KawadaWooley.CubicMordell
open Finset QuarticCompletion
open AnalyticNumberTheory.ExponentialSums
open scoped Classical

def noFourth (q : ℕ) := ∀ p : ℕ, p.Prime → ¬p^4 ∣ q

def shift {q : ℕ} [NeZero q] (a : ZMod q) (h : ℤ) :=
  ∑ x : ZMod q, ZMod.stdAddChar (a*((x+(h:ZMod q))^4-x^4))

theorem shift_eq_coeff {q : ℕ} [NeZero q] (a h : ℤ) :
    shift (a:ZMod q) h = completeCoeff a h (0:ZMod q) := by
  rw [shift,completeCoeff,ZMod.dft_apply_zero]
  apply sum_congr rfl
  intro x _
  unfold rationalPhase
  congr 1
  ring

private theorem shift_trivial {q : ℕ} [NeZero q] (a : ZMod q) (h : ℤ) : ‖shift a h‖ ≤ q := by
  unfold shift
  apply (norm_sum_le _ _).trans_eq
  simp [ZMod.card]

theorem prime_shift {p : ℕ} [Fact p.Prime] (a : ZMod p) (h : ℤ)
    (hlead : 4*a*(h:ZMod p)≠0) : ‖shift a h‖ ≤ 6*(p:ℝ)^(2/3:ℝ) := by
  let k : Triple p := (4*a*(h:ZMod p)^3,6*a*(h:ZMod p)^2,4*a*(h:ZMod p))
  have hval : shift a h=complete k*ZMod.stdAddChar (a*(h:ZMod p)^4) := by
    rw [shift,complete,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [← AddChar.map_add_eq_mul]
    congr 1
    dsimp [k,poly]
    ring
  rw [hval,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
  exact prime_complete k hlead

theorem shift_crt {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n)
    (a : ZMod (m*n)) (h : ℤ) :
    shift a h =
      shift ((m.gcdB n:ZMod m)*(ZMod.chineseRemainder hc a).1) h *
      shift ((m.gcdA n:ZMod n)*(ZMod.chineseRemainder hc a).2) h := by
  let f := QuarticMordell.leftMap hc
  let g := QuarticMordell.rightMap hc
  let F := fun u : ZMod m × ZMod n =>
    ZMod.stdAddChar ((m.gcdB n:ZMod m)*f a*((u.1+(h:ZMod m))^4-u.1^4))*
    ZMod.stdAddChar ((m.gcdA n:ZMod n)*g a*((u.2+(h:ZMod n))^4-u.2^4))
  unfold shift
  rw [sum_mul_sum]
  change _ = ∑ x : ZMod m, ∑ y : ZMod n,F (x,y)
  rw [←Fintype.sum_prod_type]
  apply Fintype.sum_equiv (ZMod.chineseRemainder hc).toEquiv
  intro x
  rw [QuarticMordell.character_crt hc]
  change ZMod.stdAddChar ((m.gcdB n:ZMod m)*f (a*((x+(h:ZMod (m*n)))^4-x^4)))*
    ZMod.stdAddChar ((m.gcdA n:ZMod n)*g (a*((x+(h:ZMod (m*n)))^4-x^4))) =
    ZMod.stdAddChar ((m.gcdB n:ZMod m)*f a*((f x+(h:ZMod m))^4-(f x)^4))*
    ZMod.stdAddChar ((m.gcdA n:ZMod n)*g a*((g x+(h:ZMod n))^4-(g x)^4))
  simp only [map_mul,map_sub,map_pow,map_add,map_intCast,mul_assoc]

theorem coefficient_transport {m n : ℕ} [NeZero m] [NeZero n] (h : m=n) (a u : ℤ) :
    ‖completeCoeff a u (0:ZMod m)‖=‖completeCoeff a u (0:ZMod n)‖ := by subst n; rfl

private theorem local_nonres {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hp5 : 5≤p) (e : ℕ) (he : 0<e) (he3 : e≤3)
    (a : ZMod (p^e)) (ha : IsUnit a) (h : ℤ) (hh : ¬p∣h.natAbs) :
    ‖shift a h‖ ≤ 6*(p^e:ℕ)^(2/3:ℝ) := by
  have hap : a.val.Coprime p := (((ZMod.isUnit_iff_coprime a.val (p^e)).mp (by simpa using ha))).of_dvd_right (dvd_pow_self _ he.ne')
  have ha' : (a.val:ZMod p)≠0 := ((ZMod.isUnit_iff_coprime ..).mpr hap).ne_zero
  have hh' : (h:ZMod p)≠0 := by
    intro h0
    exact hh (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd h p).mp h0))
  have h4 : (4:ZMod p)≠0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using hz)
    exact (by omega : ¬p≤4) (Nat.le_of_dvd (by decide) hd)
  have h12 : (12:ZMod p)≠0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 12 p).mp (by simpa using hz)
    have hh : p∣2 ∨ p∣2 ∨ p∣3 := by simpa only [show 12=2*(2*3) by decide,hp.dvd_mul] using hd
    rcases hh with h|h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  have hlead : (12:ZMod p)*(a.val:ℤ)*(h:ZMod p)≠0 := by
    push_cast
    exact mul_ne_zero (mul_ne_zero h12 ha') hh'
  have hr : 1≤(p:ℝ) := by exact_mod_cast hp.pos
  have hr0 : 0≤(p:ℝ) := Nat.cast_nonneg _
  have hval : shift a h = completeCoeff (a.val:ℤ) h (0:ZMod (p^e)) := by
    rw [←shift_eq_coeff]
    simp
  interval_cases e
  · rw [hval,coefficient_transport (pow_one p),←shift_eq_coeff,Int.cast_natCast]
    simpa only [pow_one] using prime_shift (a.val:ZMod p) h (mul_ne_zero (mul_ne_zero h4 ha') hh')
  · rw [hval,coefficient_transport (show p^2=(p^1)^2 by simp)]
    have hb := CubicStationary.prime_even_bound (a.val:ℤ) h 1 (by decide) hlead
    apply hb.trans
    simp only [pow_one]
    rw [Nat.cast_pow,←Real.rpow_natCast_mul hr0]
    have heq : (p:ℝ) ≤ (p:ℝ)^((2:ℝ)*(2/3)) := by
      conv_lhs => rw [←Real.rpow_one (p:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
    linarith
  · rw [hval,coefficient_transport (show p^3=p*(p^1)^2 by simp;ring)]
    have hb := CubicOdd.prime_odd_bound (a.val:ℤ) h 1 (by decide) hlead
    have hs : Real.sqrt (2*(p:ℝ)) ≤ p := Real.sqrt_le_iff.mpr ⟨hr0,by
      have hp' : (2:ℝ)≤p := by exact_mod_cast hp.two_le
      nlinarith only [mul_nonneg hr0 (sub_nonneg.mpr hp')]⟩
    apply hb.trans
    simp only [pow_one]
    rw [Nat.cast_pow,←Real.rpow_natCast_mul hr0]
    have hnorm : (↑(3:ℕ):ℝ)*(2/3)=2 := by norm_num
    rw [hnorm,Real.rpow_two]
    nlinarith only [mul_le_mul_of_nonneg_left hs hr0,sq_nonneg (p:ℝ)]



private theorem prime_power_shift {p e : ℕ} [Fact p.Prime] (he : 0<e) (he3 : e≤3)
    (a : ZMod (p^e)) (ha : IsUnit a) (h : ℤ) :
    ‖shift a h‖ ≤ 27*((p^e:ℕ):ℝ)^(2/3:ℝ)*((p^e).gcd h.natAbs:ℝ) := by
  have hp : p.Prime := Fact.out
  have hq : 0<p^e := pow_pos hp.pos _
  have hg : (1:ℝ) ≤ (p^e).gcd h.natAbs := by exact_mod_cast Nat.gcd_pos_of_pos_left h.natAbs hq
  have hq1 : (1:ℝ)≤(p^e:ℕ) := by exact_mod_cast hq
  have hr : 0<((p^e:ℕ):ℝ) := by positivity
  have hpow := Real.one_le_rpow hq1 (show (0:ℝ)≤2/3 by norm_num)
  have hq3 : p^e≤p^3 := Nat.pow_le_pow_right hp.pos he3
  by_cases hsmall : p≤3
  · have hb : p^e≤27 := hq3.trans (Nat.pow_le_pow_left hsmall _)
    apply (shift_trivial a h).trans
    have hh := mul_le_mul hpow hg (by norm_num) (by positivity : 0≤((p^e:ℕ):ℝ)^(2/3:ℝ))
    have hh' : ((p^e:ℕ):ℝ)≤27 := by exact_mod_cast hb
    linarith
  by_cases hd : p∣h.natAbs
  · have hdiv : p∣(p^e).gcd h.natAbs := Nat.dvd_gcd (dvd_pow_self _ he.ne') hd
    have hpg : (p:ℝ)≤(p^e).gcd h.natAbs := by exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hq) hdiv
    have hroot : ((p^e:ℕ):ℝ)^(1/3:ℝ)≤p := by
      calc
        _ ≤ ((p:ℝ)^3)^(1/3:ℝ) := Real.rpow_le_rpow hr.le (by exact_mod_cast hq3) (by norm_num)
        _ = _ := by rw [←Real.rpow_natCast_mul (Nat.cast_nonneg p)];norm_num
    have hh := mul_le_mul_of_nonneg_left (hroot.trans hpg) (by positivity : 0≤((p^e:ℕ):ℝ)^(2/3:ℝ))
    rw [←Real.rpow_add hr,show (2/3+1/3:ℝ)=1 by norm_num,Real.rpow_one] at hh
    apply (shift_trivial a h).trans
    nlinarith only [hh,mul_nonneg (Real.rpow_nonneg hr.le (2/3:ℝ)) (Nat.cast_nonneg ((p^e).gcd h.natAbs))]
  have hp5 : 5≤p := by
    by_contra! hlt
    have heq : p=4 := by omega
    norm_num [heq] at hp
  have hloc := local_nonres hp hp5 e he he3 a ha h hd
  nlinarith only [hloc,mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hr.le (2/3:ℝ)),hpow]

/-- Complete untwisted cubic bound at every denominator free of fourth powers. -/
theorem fourth_power_free_shift {q : ℕ} [hq : NeZero q] (hs : noFourth q)
    (a : ZMod q) (ha : IsUnit a) (h : ℤ) :
    ‖shift a h‖ ≤ (q.divisors.card:ℝ)^5*(q:ℝ)^(2/3:ℝ)*(q.gcd h.natAbs:ℝ) := by
  revert hq hs a ha
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => intro hn; exact (NeZero.ne (0:ℕ) rfl).elim
  | one =>
    intro _ _ a _
    simpa using shift_trivial a h
  | prime_pow p e hp he =>
    intro _ hs a ha
    let _ : Fact p.Prime := ⟨hp⟩
    have he3 : e≤3 := by
      by_contra! hlt
      exact hs p hp (pow_dvd_pow p (by omega))
    apply (prime_power_shift he he3 a ha h).trans
    gcongr
    have hc : 2≤(p^e).divisors.card := by
      rw [Nat.divisors_prime_pow hp,card_map,card_range]
      omega
    have hc' : (2:ℝ)≤(p^e).divisors.card := by exact_mod_cast hc
    exact (by norm_num : (27:ℝ)≤2^5).trans (pow_le_pow_left₀ (by norm_num) hc' _)
  | coprime m n hm hn hc ih ih' =>
    intro _ hs a ha
    let _ : NeZero m := ⟨by omega⟩
    let _ : NeZero n := ⟨by omega⟩
    obtain ⟨hu,hv⟩ := QuarticMordell.unit_factors hc
    have hx : IsUnit (m.gcdB n*(ZMod.chineseRemainder hc a).1) := hu.mul (ha.map (QuarticMordell.leftMap hc))
    have hy : IsUnit (m.gcdA n*(ZMod.chineseRemainder hc a).2) := hv.mul (ha.map (QuarticMordell.rightMap hc))
    have hl : noFourth m := fun p hp hd => hs p hp (hd.trans (dvd_mul_right m n))
    have hr : noFourth n := fun p hp hd => hs p hp (hd.trans (dvd_mul_left n m))
    rw [shift_crt hc,norm_mul]
    apply (mul_le_mul (ih hl _ hx) (ih' hr _ hy) (norm_nonneg _) (by positivity)).trans_eq
    rw [hc.card_divisors_mul,Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Nat.gcd_comm (m*n),hc.gcd_mul,Nat.gcd_comm _ m,Nat.gcd_comm _ n,Nat.cast_mul]
    ring

end KawadaWooley.CubicMordell
end
end

section
noncomputable section
namespace KawadaWooley.CubicMordell
open Finset CubicStationary QuarticCompletion
open scoped Classical

theorem range_eq_shift {q : ℕ} [NeZero q] (a h : ℤ) : shiftRange q a h=shift (a:ZMod q) h := by
  rw [shift,range_residues,shiftRange]
  rfl

private theorem range_bound {q : ℕ} [NeZero q] (a h : ℤ) : ‖shiftRange q a h‖ ≤ q := by
  rw [shiftRange]
  exact (norm_sum_le _ _).trans_eq (by simp [natPhase])

private theorem rpow_scale {p : ℕ} (k : ℕ) :
    ((p^k:ℕ):ℝ)^(2/3:ℝ)=(p:ℝ)^((k:ℝ)*(2/3)) := by
  rw [Nat.cast_pow,Real.rpow_natCast_mul (Nat.cast_nonneg _)]

private theorem good_unit_all {p : ℕ} [Fact p.Prime] (hp5 : 5≤p) (k : ℕ) (hk : 0<k)
    (a h : ℤ) (ha : (a:ZMod p)≠0) (hh : (h:ZMod p)≠0) :
    ‖shiftRange (p^k) a h‖ ≤ 6*((p^k:ℕ):ℝ)^(2/3:ℝ) := by
  have hp : p.Prime := Fact.out
  have hpR : (1:ℝ)≤p := by exact_mod_cast hp.pos
  have h12 : (12:ZMod p)≠0 := by
    intro hz
    obtain ⟨s,L,_,h,hL,_,hs⟩ := split_twelve hp
    rw [hs hp5,pow_zero,one_mul] at h
    exact hL (h ▸ ((ZMod.natCast_eq_zero_iff 12 p).mp (by simpa using hz)))
  have hlead : (12:ZMod p)*(a:ZMod p)*(h:ZMod p)≠0 := mul_ne_zero (mul_ne_zero h12 ha) hh
  rw [range_eq_shift,shift_eq_coeff]
  by_cases h1 : k=1
  · subst k
    rw [coefficient_transport (pow_one p),←shift_eq_coeff]
    have h4 : (4:ZMod p)≠0 := fun hz => h12 (by linear_combination 3*hz)
    simpa only [pow_one] using prime_shift (a:ZMod p) h (mul_ne_zero (mul_ne_zero h4 ha) hh)
  let s := k/2
  have hs : 0<s := by dsimp [s];omega
  have hpower (t : ℕ) (ht : (t:ℝ)≤(k:ℝ)*(2/3)) : ((p^t:ℕ):ℝ) ≤ ((p^k:ℕ):ℝ)^(2/3:ℝ) := by
    rw [rpow_scale,Nat.cast_pow,←Real.rpow_natCast (p:ℝ) t]
    exact Real.rpow_le_rpow_of_exponent_le hpR ht
  by_cases hpar : k % 2=0
  · have hk' : k=s*2 := by dsimp [s];omega
    rw [coefficient_transport (show p^k=(p^s)^2 by rw [←pow_mul,hk'])]
    apply (prime_even_bound a h s hs hlead).trans
    have hsk : (k:ℝ)=(s:ℝ)*2 := by exact_mod_cast hk'
    have hsc : 0≤(s:ℝ) := Nat.cast_nonneg _
    have hx := hpower s (by linarith)
    nlinarith only [hx,Real.rpow_nonneg (Nat.cast_nonneg (p^k)) (2/3:ℝ)]
  · have hk' : k=s*2+1 := by dsimp [s];omega
    rw [coefficient_transport (show p^k=p*(p^s)^2 by rw [hk',pow_succ',pow_mul])]
    apply (CubicOdd.prime_odd_bound a h s hs hlead).trans
    have hsk : (k:ℝ)=(s:ℝ)*2+1 := by exact_mod_cast hk'
    have hsc : 1≤(s:ℝ) := by exact_mod_cast hs
    have hx := hpower (s+1) (by push_cast;linarith)
    have hsqrt : Real.sqrt (2*(p:ℝ))≤p := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by
      have h2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
      nlinarith only [mul_nonneg (Nat.cast_nonneg p (α := ℝ)) (sub_nonneg.mpr h2)]⟩
    have hb := mul_le_mul_of_nonneg_left hsqrt (show 0≤((p^s:ℕ):ℝ) by positivity)
    rw [pow_succ,Nat.cast_mul] at hx
    nlinarith only [hb,hx,Real.rpow_nonneg (Nat.cast_nonneg (p^k)) (2/3:ℝ)]

private theorem trivial_scale {p k r c : ℕ} (hp : 1≤p) (hk : k≤3*(r+c))
    (hc : p^c≤27) (a h : ℤ) [NeZero p] :
    ‖shiftRange (p^k) a h‖ ≤ 27*((p^k:ℕ):ℝ)^(2/3:ℝ)*(p:ℝ)^r := by
  have hpR : (1:ℝ)≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hkR : (k:ℝ)≤3*(r+c:ℝ) := by exact_mod_cast hk
  have hq0 := pow_pos hp0 k
  have hroot : ((p^k:ℕ):ℝ)^(1/3:ℝ) ≤ (p:ℝ)^(r+c) := by
    rw [Nat.cast_pow,←Real.rpow_natCast_mul hp0.le,←Real.rpow_natCast (p:ℝ) (r+c)]
    apply Real.rpow_le_rpow_of_exponent_le hpR
    push_cast
    linarith
  have hcR : (p:ℝ)^c≤27 := by exact_mod_cast hc
  rw [pow_add] at hroot
  have hx := mul_le_mul_of_nonneg_left (hroot.trans (mul_le_mul_of_nonneg_left hcR (pow_nonneg hp0.le r)))
    (show 0≤((p^k:ℕ):ℝ)^(2/3:ℝ) by positivity)
  rw [←Real.rpow_add (by positivity),show (2/3+1/3:ℝ)=1 by norm_num,Real.rpow_one] at hx
  exact (range_bound a h).trans (hx.trans_eq (by ring))

private theorem recursion_scale {p k r : ℕ} (hp : 1≤p) (hk : 4≤k) (hr : 1≤r) :
    (p:ℝ)^3*(((p^(k-4):ℕ):ℝ)^(2/3:ℝ)*(p:ℝ)^(r-1)) ≤
    ((p^k:ℕ):ℝ)^(2/3:ℝ)*(p:ℝ)^r := by
  have hpR : (1:ℝ)≤p := by exact_mod_cast hp
  have hp0 : 0<(p:ℝ) := by linarith
  rw [rpow_scale,rpow_scale,←Real.rpow_natCast (p:ℝ) 3,←Real.rpow_natCast (p:ℝ) (r-1),
    ←Real.rpow_natCast (p:ℝ) r,←Real.rpow_add hp0,←Real.rpow_add hp0,←Real.rpow_add hp0]
  apply Real.rpow_le_rpow_of_exponent_le hpR
  rw [Nat.cast_sub hr,Nat.cast_sub hk]
  norm_num
  linarith



private theorem valuation_bound {p : ℕ} [Fact p.Prime] (a : ℤ) (ha : (a:ZMod p)≠0) (k : ℕ) :
    ∀ (r : ℕ) (u : ℤ), (u:ZMod p)≠0 →
      ‖shiftRange (p^k) a ((p:ℤ)^r*u)‖ ≤ 27*((p^k:ℕ):ℝ)^(2/3:ℝ)*(p:ℝ)^r := by
  have hp : p.Prime := Fact.out
  let c : ℕ := if p≤3 then 3 else 0
  have hc : p^c≤27 := by
    dsimp [c];split_ifs with h
    · exact Nat.pow_le_pow_left h _
    · norm_num
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r u hu
    by_cases htriv : k≤3*(r+c)
    · exact trivial_scale hp.pos htriv hc ..
    have hk : 0<k := by omega
    by_cases hr : r=0
    · subst r
      simp only [pow_zero,one_mul,mul_one]
      by_cases hsmall : p≤3
      · have hc' : c=3 := ite_eq_left hsmall
        have hk8 : 8≤k := by omega
        have hp' : p=2 ∨ p=3 := by have := hp.two_le;omega
        rw [small_prime_vanishing hp' hk8 a u ha hu,norm_zero]
        positivity
      · have hp5 := hp.five_le_of_ne_two_of_ne_three (by omega) (by omega)
        apply (good_unit_all hp5 k hk a u ha hu).trans
        gcongr
        norm_num
    · have hr' := Nat.pos_of_ne_zero hr
      obtain ⟨s,L,hs,h12,hL,hs',hgood⟩ := split_twelve hp
      have hk4 : 4≤k := by omega
      have hstep : 2*(r+s)+2≤k := by
        by_cases hsmall : p≤3
        · have hc' : c=3 := ite_eq_left hsmall
          omega
        · have hp5 := hp.five_le_of_ne_two_of_ne_three (by omega) (by omega)
          have hs0 := hgood hp5
          omega
      have hred := singular_step (k := k) (r := r) a u ha hu hr' hs h12 hL hs' hk4 hstep
      rw [hred,norm_mul,norm_pow,Complex.norm_natCast]
      have hi := ih (k-4) (by omega) (r-1) u hu
      have hsc := recursion_scale hp.pos hk4 hr'
      apply (mul_le_mul_of_nonneg_left hi (by positivity)).trans
      nlinarith only [hsc]

/-- Uniform local estimate at every prime power, including all singular shifts and the primes
2 and 3. One factor of the shift gcd is retained. -/
theorem prime_power_all {p : ℕ} [Fact p.Prime] (k : ℕ) (a h : ℤ) (ha : (a:ZMod p)≠0) :
    ‖shiftRange (p^k) a h‖ ≤ 27*((p^k:ℕ):ℝ)^(2/3:ℝ)*((p^k).gcd h.natAbs:ℝ) := by
  have hp : p.Prime := Fact.out
  have hq := pow_pos hp.pos k
  have hq1 : (1:ℝ)≤(p^k:ℕ) := by exact_mod_cast hq
  have hn := Real.one_le_rpow hq1 (show (0:ℝ)≤2/3 by norm_num)
  by_cases hdiv : p^k∣h.natAbs
  · rw [Nat.gcd_eq_left hdiv]
    apply (range_bound a h).trans
    nlinarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (p^k) (α := ℝ)),
      Nat.cast_nonneg (p^k) (α := ℝ)]
  have hh : h.natAbs≠0 := fun h0 => hdiv (h0 ▸ dvd_zero _)
  obtain ⟨r,w,hw,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hh p hp.ne_one
  have hr : r≤k := by
    by_contra! hlt
    exact hdiv (he ▸ dvd_mul_of_dvd_left (pow_dvd_pow _ hlt.le) _)
  have hd : p^r∣(p^k).gcd h.natAbs := Nat.dvd_gcd (pow_dvd_pow _ hr) (he ▸ dvd_mul_right _ _)
  have hgc : (p:ℝ)^r≤(p^k).gcd h.natAbs := by exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hq) hd
  have hw' : (w:ZMod p)≠0 := fun hz => hw ((ZMod.natCast_eq_zero_iff ..).mp hz)
  have he' : (h.natAbs:ℤ)=(p:ℤ)^r*w := by exact_mod_cast he
  obtain ⟨u,hu,heu⟩ : ∃ u : ℤ,(u:ZMod p)≠0 ∧ h=(p:ℤ)^r*u := by
    rcases le_or_gt 0 h with h0|h0
    · exact ⟨w,by simpa using hw',(show (h.natAbs:ℤ)=h by rw [Int.natCast_natAbs,abs_of_nonneg h0]).symm.trans he'⟩
    · refine ⟨-(w:ℤ),by simpa using hw',?_⟩
      rw [Int.natCast_natAbs,abs_of_nonpos h0.le] at he'
      linarith
  have hi := valuation_bound a ha k r u hu
  rw [←heu] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hgc (by positivity))

end KawadaWooley.CubicMordell
end
end

section
noncomputable section
namespace KawadaWooley.CubicMordell
open Finset QuarticMinor CubicWeyl QuarticCompletion QuarticPruning QuarticDifference
open AnalyticNumberTheory.ExponentialSums
open scoped Classical

/-- At q at least P to the three-quarters the cubic Mordell exponent puts the entire
local kernel at its minor-arc scale, uniformly throughout the positive half-arc. -/
theorem upper_of_coeff {ε A D : ℝ} (hε : 0<ε) (hA : 0<A) (hD : 0<D) :
    ∃ C : ℝ,0<C ∧ ∀ {q H : ℕ} [NeZero q] (a : ℤ) (P W β : ℝ),
      a.natAbs.Coprime q → 1≤P → 0<H → (H:ℝ)≤P → (H:ℝ)≤D*P^(1/4:ℝ) →
      P^(3/4:ℝ)≤q → (q:ℝ)≤P → ⌊cutoff P W⌋≤(H:ℤ) → 0≤β → β*H*P^2*q≤1/100 →
      (∀ h ∈ allowedShifts P W, ‖completeCoeff (a:ℤ) h (0:ZMod q)‖ ≤ A*(q:ℝ)^(2/3+ε/4)*(q.gcd h.natAbs:ℝ)) →
      ‖shortKernel P W ((a:ℝ)/q+β)‖ ≤ C*P^(1+ε) := by
  let η := ε/4
  have hη : 0<η := by dsimp [η];positivity
  obtain ⟨C,hC,he⟩ := completion_power hη
  obtain ⟨B,hB,hdiv⟩ := card_divisors_le_rpow hη
  let L := 1+η⁻¹
  have hL : 0<L := by dsimp [L];positivity
  refine ⟨C*D+8*A*D*B*L,by positivity,?_⟩
  intro q H _ a P W β ha hp hH hHP hHd hK hqP hcut hb hs hc
  have hp0 : 0<P := zero_lt_one.trans_le hp
  have hq := NeZero.pos q
  have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hH1 : (1:ℝ)≤H := by exact_mod_cast hH
  have hb' : β*H*P^2≤1/100 := (le_mul_of_one_le_right (by positivity) hq1).trans hs
  have hm := mainTerm_envelope (a:ℤ) hp0 hb (show 0≤A*(q:ℝ)^(2/3+η) by positivity) hcut hb' hc
  have herr := he a ha hH hp0 hb hqP hHP hcut hs
  have hkernel := norm_sub_le (shortKernel P W ((a:ℝ)/q+β)-mainTerm (q := q) (a:ℤ) P W β)
    (-mainTerm (q := q) (a:ℤ) P W β)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hkernel
  have he' : C*H*P^(3/4+η)≤ C*D*P^(1+ε) := by
    calc
      _ ≤ C*(D*P^(1/4:ℝ))*P^(3/4+η) := by gcongr
      _ = C*D*(P^(1/4:ℝ)*P^(3/4+η)) := by ring
      _ ≤ _ := by
        rw [←Real.rpow_add hp0]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hp
        change 1/4+(3/4+ε/4)≤1+ε
        linarith
  have hg := sum_gcd_damped (H := H) hq (t := 0) le_rfl
  simp only [zero_mul,add_zero,div_one] at hg
  have hlog : 1+Real.log H ≤ L*P^η := by
    have hh := Real.log_le_rpow_div (show (0:ℝ)≤H by positivity) hη
    have hh' := Real.rpow_le_rpow (show (0:ℝ)≤H by positivity) hHP hη.le
    dsimp [L]
    rw [add_mul,one_mul,mul_comm η⁻¹,←div_eq_mul_inv]
    exact add_le_add (Real.one_le_rpow hp hη.le) (hh.trans (div_le_div_of_nonneg_right hh' hη.le))
  have hsum : (∑ n ∈ Icc 1 H,(q.gcd n:ℝ)*P/(1+β*n*P^3)) ≤
      P*(H*(B*P^η)*(L*P^η)) := by
    calc
      _ ≤ ∑ n ∈ Icc 1 H,(q.gcd n:ℝ)*P := sum_le_sum (fun n _ =>
        div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))
      _ = P*(∑ n ∈ Icc 1 H,(q.gcd n:ℝ)) := by rw [←sum_mul,mul_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hp0.le
        apply hg.trans
        gcongr
        exact (hdiv q hq).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hqr.le hqP hη.le) hB.le)
  have haQ : 8*(A*(q:ℝ)^(2/3+η))/q =
      8*A*((q:ℝ)^(-(1/3):ℝ)*(q:ℝ)^η) := by
    rw [←Real.rpow_add hqr,show -((1/3):ℝ)+η=(2/3+η)-1 by ring,Real.rpow_sub hqr,Real.rpow_one]
    ring
  have hdec : (q:ℝ)^(-(1/3):ℝ) ≤ P^(-(1/4):ℝ) := by
    apply (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp0 _) hK (by norm_num)).trans_eq
    rw [←Real.rpow_mul hp0.le];norm_num
  have hmain : ‖mainTerm (q := q) (a:ℤ) P W β‖ ≤ (8*A*D*B*L)*P^(1+ε) := by
    rw [haQ] at hm
    apply hm.trans
    calc
      _ ≤ 8*A*(P^(-(1/4):ℝ)*P^η)*(P*(D*P^(1/4:ℝ)*(B*P^η)*(L*P^η))) := by
        apply mul_le_mul _ (hsum.trans _) (sum_nonneg fun _ _ => by positivity) (by positivity)
        · gcongr
        · gcongr
      _ = (8*A*D*B*L)*(P^(-(1/4):ℝ)*P^(1/4:ℝ)*P^η*P^η*P^η*P^(1:ℝ)) := by rw [Real.rpow_one];ring
      _ ≤ _ := by
        rw [←Real.rpow_add hp0,←Real.rpow_add hp0,←Real.rpow_add hp0,←Real.rpow_add hp0,←Real.rpow_add hp0]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hp
        change -(1/4)+(1/4)+ε/4+ε/4+ε/4+1≤1+ε
        linarith
  exact (hkernel.trans (add_le_add (herr.trans he') hmain)).trans_eq (by ring)

end KawadaWooley.CubicMordell
end
end

section
noncomputable section
namespace KawadaWooley.CubicMordell
open Finset QuarticCompletion QuarticDifference
open AnalyticNumberTheory.ExponentialSums
open scoped Classical

/-- Multiplying the prime-power estimates for every modulus; no squarefreeness is needed. -/
theorem all_moduli_shift {q : ℕ} [hq : NeZero q] (a : ZMod q) (ha : IsUnit a) (h : ℤ) :
    ‖shift a h‖ ≤ (q.divisors.card:ℝ)^5*(q:ℝ)^(2/3:ℝ)*(q.gcd h.natAbs:ℝ) := by
  revert hq a ha
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => intro hn; exact (NeZero.ne (0:ℕ) rfl).elim
  | one =>
    intro _ a _
    simp [shift]
  | prime_pow p e hp he =>
    intro _ a ha
    let _ : Fact p.Prime := ⟨hp⟩
    have hap : a.val.Coprime p := (((ZMod.isUnit_iff_coprime a.val (p^e)).mp (by simpa using ha))).of_dvd_right (dvd_pow_self _ he.ne')
    have ha' : ((a.val:ℤ):ZMod p)≠0 := by simpa using ((ZMod.isUnit_iff_coprime ..).mpr hap).ne_zero
    have hloc := prime_power_all e a.val h ha'
    rw [range_eq_shift,Int.cast_natCast,ZMod.natCast_zmod_val] at hloc
    apply hloc.trans
    gcongr
    have hc : 2≤(p^e).divisors.card := by rw [Nat.divisors_prime_pow hp,card_map,card_range];omega
    have hc' : (2:ℝ)≤(p^e).divisors.card := by exact_mod_cast hc
    exact (by norm_num : (27:ℝ)≤2^5).trans (pow_le_pow_left₀ (by norm_num) hc' _)
  | coprime m n hm hn hc ih ih' =>
    intro _ a ha
    let _ : NeZero m := ⟨by omega⟩
    let _ : NeZero n := ⟨by omega⟩
    obtain ⟨hu,hv⟩ := QuarticMordell.unit_factors hc
    have hx : IsUnit (m.gcdB n*(ZMod.chineseRemainder hc a).1) := hu.mul (ha.map (QuarticMordell.leftMap hc))
    have hy : IsUnit (m.gcdA n*(ZMod.chineseRemainder hc a).2) := hv.mul (ha.map (QuarticMordell.rightMap hc))
    rw [shift_crt hc,norm_mul]
    apply (mul_le_mul (ih _ hx) (ih' _ hy) (norm_nonneg _) (by positivity)).trans_eq
    rw [hc.card_divisors_mul,Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Nat.gcd_comm (m*n),hc.gcd_mul,Nat.gcd_comm _ m,Nat.gcd_comm _ n,Nat.cast_mul]
    ring

/-- The cubic complete coefficient with the exponent 2/3 at every modulus. -/
theorem all_moduli_coefficient {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q] (a h : ℤ), a.natAbs.Coprime q →
      ‖completeCoeff (a:ℤ) h (0:ZMod q)‖ ≤ C*(q:ℝ)^(2/3+ε)*(q.gcd h.natAbs:ℝ) := by
  obtain ⟨C,hC,hd⟩ := card_divisors_le_rpow (show 0<ε/5 by positivity)
  refine ⟨C^5,by positivity,?_⟩
  intro q _ a h ha
  have hq := NeZero.pos q
  have hr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hau : IsUnit (a:ZMod q) := by
    have hu : IsUnit (a.natAbs:ZMod q) := (ZMod.isUnit_iff_coprime ..).mpr ha
    have hcoe : ((a.natAbs:ℤ):ZMod q)=(a.natAbs:ZMod q) := by simp
    rw [←hcoe,Int.natCast_natAbs] at hu
    rcases le_or_gt 0 a with h0|h0
    · simpa [abs_of_nonneg h0] using hu
    · simpa [abs_of_nonpos h0.le] using hu
  rw [←shift_eq_coeff]
  apply (all_moduli_shift _ hau h).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ (C*(q:ℝ)^(ε/5))^5*(q:ℝ)^(2/3:ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hd q hq) _) (by positivity)
    _ = _ := by
      rw [mul_pow,←Real.rpow_mul_natCast hr.le _ 5,mul_assoc,←Real.rpow_add hr]
      congr 2
      norm_num
      ring

/-- Every positive rational half-arc in the upper denominator range of Vaughan's quartic
diminishing-ranges step is controlled by the minor-arc scale. -/
theorem upper_kernel {ε D : ℝ} (hε : 0<ε) (hD : 0<D) :
    ∃ C : ℝ,0<C ∧ ∀ {q H : ℕ} [NeZero q] (a : ℤ) (P W β : ℝ),
      a.natAbs.Coprime q → 1≤P → 0<H → (H:ℝ)≤P → (H:ℝ)≤D*P^(1/4:ℝ) →
      P^(3/4:ℝ)≤q → (q:ℝ)≤P → ⌊cutoff P W⌋≤(H:ℤ) → 0≤β → β*H*P^2*q≤1/100 →
      ‖shortKernel P W ((a:ℝ)/q+β)‖ ≤ C*P^(1+ε) := by
  obtain ⟨A,hA,ha⟩ := all_moduli_coefficient (show 0<ε/4 by positivity)
  obtain ⟨C,hC,h⟩ := upper_of_coeff hε hA hD
  refine ⟨C,hC,?_⟩
  intro q H _ a P W β hc hp hH hHP hHd hK hqP hcut hb hs
  exact h a P W β hc hp hH hHP hHd hK hqP hcut hb hs (fun z _ => ha a z hc)

private theorem norm_kernel_neg (P W α : ℝ) :
    ‖shortKernel P W (-α)‖ = ‖shortKernel P W α‖ := by
  rw [kernel_eq_cubic,kernel_eq_cubic,← norm_star (∑ z ∈ shifts P W, AnalyticNumberTheory.AdditiveNumberTheory.e (α * (cubicPhase (z.1:ℤ) z.2:ℝ))),star_sum]
  apply congrArg (fun z : ℂ => ‖z‖)
  apply sum_congr rfl
  intro z _
  rw [AnalyticNumberTheory.AdditiveNumberTheory.star_e,neg_mul]


/-- Both halves of every upper-denominator arc, including arbitrary signed numerators. -/
theorem upper_kernel_abs {ε D : ℝ} (hε : 0<ε) (hD : 0<D) :
    ∃ C : ℝ,0<C ∧ ∀ {q H : ℕ} [NeZero q] (a : ℤ) (P W β : ℝ),
      a.natAbs.Coprime q → 1≤P → 0<H → (H:ℝ)≤P → (H:ℝ)≤D*P^(1/4:ℝ) →
      P^(3/4:ℝ)≤q → (q:ℝ)≤P → ⌊cutoff P W⌋≤(H:ℤ) → |β| *H*P^2*q≤1/100 →
      ‖shortKernel P W ((a:ℝ)/q+β)‖ ≤ C*P^(1+ε) := by
  obtain ⟨C,hC,h⟩ := upper_kernel hε hD
  refine ⟨C,hC,?_⟩
  intro q H _ a P W β ha hp hH hHP hHd hK hqP hcut hs
  rcases le_or_gt 0 β with hb|hb
  · rw [abs_of_nonneg hb] at hs
    exact h a P W β ha hp hH hHP hHd hK hqP hcut hb hs
  · rw [abs_of_nonpos hb.le] at hs
    have hm := h (-a) P W (-β) (by simpa using ha) hp hH hHP hHd hK hqP hcut (neg_nonneg.mpr hb.le) hs
    rw [show (a:ℝ)/q+β = -(((-a:ℤ):ℝ)/q+ -β) by push_cast;ring,norm_kernel_neg]
    exact hm

end KawadaWooley.CubicMordell
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset MeasureTheory QuarticDifference QuarticPruning
open AnalyticNumberTheory.ExponentialSums
open AnalyticNumberTheory.AdditiveNumberTheory (continuous_e)
open scoped Classical

/-- Outside the central interval of width 1/(100 P³ q^(1/4)), the completed kernel
itself is of minor-arc size for the two outer extensions, where H ≪ P^(1/4).
This estimate holds for every denominator q≤P on the local rational arcs. -/
theorem middle_far_positive {ε D : ℝ} (hε : 0<ε) (hD : 1≤D) :
    ∃ C : ℝ, 0<C ∧ ∀ (P W β : ℝ) (q H : ℕ) (a : ℤ), 1≤P → 0<q → 0<H → a.natAbs.Coprime q →
      (q:ℝ)≤P → (H:ℝ)≤P → (H:ℝ)≤D*P^(1/4:ℝ) → ⌊cutoff P W⌋≤(H:ℤ) →
      0≤β → β*H*P^2*q≤1/100 → 1≤100*(β*P^3)*(q:ℝ)^(1/4:ℝ) →
      ‖shortKernel P W ((a:ℝ)/q+β)‖ ≤ C*P^(1+ε) := by
  let η := min (ε/4) (1/8)
  have hη : 0<η := lt_min (by positivity) (by norm_num)
  have hηε : η≤ε/4 := min_le_left ..
  obtain ⟨C,hC,hk⟩ := CubicWeyl.kernel_weyl_major hη
  obtain ⟨L,hL,hdiv⟩ := card_divisors_le_rpow hη
  refine ⟨C*(100*L*(1+1/η)+D),by positivity,?_⟩
  intro P W β q H a hP hq hH hcop hqP hHP hH' hcut hβ hsmall hfar
  let _ : NeZero q := ⟨hq.ne'⟩
  have hp : 0<P := by linarith
  have hpr := Real.one_le_rpow hP hη.le
  have hτ : (q.divisors.card:ℝ) ≤ L*P^η :=
    (hdiv _ hq).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hqP hη.le) hL.le)
  have hl : 1+Real.log H ≤ (1+1/η)*P^η := by
    have hb := Real.log_le_rpow_div hp.le hη
    have hl' := Real.log_le_log (show 0<(H:ℝ) by exact_mod_cast hH) hHP
    calc
      _ ≤ P^η+P^η/η := add_le_add hpr (hl'.trans hb)
      _ = _ := by ring
  have hd := sum_gcd_damped (H := H) hq (show 0≤β*P^3 by positivity)
  have hfrac : (H:ℝ)/(1+β*P^3*H) ≤ 100*(q:ℝ)^(1/4:ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    have hqpow := Real.rpow_nonneg (Nat.cast_nonneg q : 0≤(q:ℝ)) (1/4:ℝ)
    nlinarith only [hqpow,mul_le_mul_of_nonneg_right hfar (Nat.cast_nonneg H : 0≤(H:ℝ))]
  have he : (∑ h ∈ Icc 1 H,(q.gcd h:ℝ)*P/(1+β*h*P^3)) ≤
      P*((100*(q:ℝ)^(1/4:ℝ))*(L*P^η)*((1+1/η)*P^η)) := by
    calc
      _ = P*∑ h ∈ Icc 1 H,(q.gcd h:ℝ)/(1+(β*P^3)*h) := by
        rw [mul_sum];apply sum_congr rfl;intro h _;ring
      _ ≤ P*(((H:ℝ)/(1+β*P^3*H))*(q.divisors.card:ℝ)*(1+Real.log H)) :=
        mul_le_mul_of_nonneg_left hd hp.le
      _ ≤ _ := by
        have hlog := Real.log_natCast_nonneg H
        have hbase : 0≤(H:ℝ)/(1+β*P^3*H) := by positivity
        gcongr
  have hw := hk a hcop hH hp hβ hqP hHP hcut hsmall
  have he' : (q:ℝ)^(-1/4+η)*(∑ h ∈ Icc 1 H,(q.gcd h:ℝ)*P/(1+β*h*P^3)) ≤
      (100*L*(1+1/η))*P^(1+ε) := by
    apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
    calc
      _ = (100*L*(1+1/η))*((q:ℝ)^(-1/4+η)*(q:ℝ)^(1/4:ℝ)*P^η*P^η*P^(1:ℝ)) := by rw [Real.rpow_one];ring
      _ ≤ _ := by
        rw [←Real.rpow_add (show 0<(q:ℝ) by positivity),show -(1:ℝ)/4+η+1/4=η by ring]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ P^η*P^η*P^η*P^(1:ℝ) := by gcongr
          _ = P^(η+η+η+1) := by rw [←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_add hp]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hP (by linarith)
  apply hw.trans
  have herr : (H:ℝ)*P^(3/4+η)≤D*P^(1+ε) := by
    apply (mul_le_mul_of_nonneg_right hH' (by positivity)).trans
    rw [mul_assoc,←Real.rpow_add hp]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.rpow_le_rpow_of_exponent_le hP;linarith
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add he' herr) hC.le]

theorem norm_kernel_neg (P W α : ℝ) :
    ‖shortKernel P W (-α)‖ = ‖shortKernel P W α‖ := by
  rw [kernel_eq_cubic,kernel_eq_cubic,← norm_star (∑ z ∈ shifts P W, AnalyticNumberTheory.AdditiveNumberTheory.e (α * (cubicPhase (z.1:ℤ) z.2:ℝ))),star_sum]
  apply congrArg (fun z : ℂ => ‖z‖)
  apply sum_congr rfl
  intro z _
  rw [AnalyticNumberTheory.AdditiveNumberTheory.star_e,neg_mul]


/-- Both signs of the displacement beyond the denominator-dependent pruned arc. -/
theorem middle_far_kernel {ε D : ℝ} (hε : 0<ε) (hD : 1≤D) :
    ∃ C : ℝ,0<C ∧ ∀ (P W β : ℝ) (q H : ℕ) (a : ℤ), 1≤P → 0<q → 0<H →
      a.natAbs.Coprime q → (q:ℝ)≤P → (H:ℝ)≤P → (H:ℝ)≤D*P^(1/4:ℝ) →
      ⌊cutoff P W⌋≤(H:ℤ) → |β| *H*P^2*q≤1/100 → middleWidth P q≤|β| →
      ‖shortKernel P W ((a:ℝ)/q+β)‖ ≤ C*P^(1+ε) := by
  obtain ⟨C,hC,h⟩ := middle_far_positive hε hD
  refine ⟨C,hC,?_⟩
  intro P W β q H a hp hq hH ha hqP hHP hHd hcut hs hf
  have hfar : 1≤100*(|β| * P^3)*(q:ℝ)^(1/4:ℝ) := by
    have hp' : 0<P := zero_lt_one.trans_le hp
    have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
    rw [middleWidth,div_le_iff₀ (by positivity)] at hf
    linarith only [hf]
  rcases le_or_gt 0 β with hb|hb
  · rw [abs_of_nonneg hb] at hs hfar
    exact h P W β q H a hp hq hH ha hqP hHP hHd hcut hb hs hfar
  · rw [abs_of_nonpos hb.le] at hs hfar
    have hm := h P W (-β) q H (-a) hp hq hH (by simpa using ha) hqP hHP hHd hcut (by linarith) hs hfar
    rw [show (a:ℝ)/q+β = -(((-a:ℤ):ℝ)/q+ -β) by push_cast;ring,norm_kernel_neg]
    exact hm

end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset QuarticDifference QuarticMinor
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

def outerWidth (r : ℕ) (P : ℝ) := r*(2*P^(13/16:ℝ))^4

/-- On Vaughan's whole shifted period the quartic kernel is of minor-arc size except
on the reduced central arcs of radius 1/(100 P³ q^(1/4)) with q below P^(3/4). -/
theorem outer_kernel_support {ε D : ℝ} (hε : 0<ε) (hD : 1≤D) (r : ℕ) (hr : 1≤r) :
    ∃ C : ℝ,0<C ∧ ∀ (P : ℝ) (H : ℕ), 1≤P → 0<H → (H:ℝ)≤P → (H:ℝ)≤D*P^(1/4:ℝ) →
      ⌊cutoff P (outerWidth r P)⌋≤(H:ℤ) →
      let X := 100*D*P^(9/4:ℝ)
      ∀ x∈Set.Icc (-(1/X)) (-(1/X)+1),
      ‖shortKernel P (outerWidth r P) x‖≤C*P^(1+ε) ∨
        ∃ q∈majorArcDenoms (P^(3/4:ℝ)),∃ a∈coprimeResidues q,
          x∈Set.Icc ((a:ℝ)/q-middleWidth P q) ((a:ℝ)/q+middleWidth P q) := by
  obtain ⟨A,hA,hminor⟩ := diminishing_range_minor_arcs (A:=100*D) (μ:=13/16) hε
    (by linarith) (by norm_num) (by norm_num) r hr
  obtain ⟨B,hB,hupper⟩ := CubicMordell.upper_kernel_abs hε (zero_lt_one.trans_le hD)
  obtain ⟨E,hE,hfar⟩ := middle_far_kernel hε hD
  refine ⟨max A (max B E),hA.trans_le (le_max_left ..),?_⟩
  intro P H hp hH hHP hHd hcut X x hx
  have hp0 := zero_lt_one.trans_le hp
  have hD0 := zero_lt_one.trans_le hD
  have hPpow : 0≤P^(1+ε) := by positivity
  by_cases hM : x∈majorArcs P X
  · simp only [majorArcs,Set.mem_iUnion] at hM
    obtain ⟨q,hq,a,ha,harc⟩ := hM
    have hq0 : 0<q := (mem_Icc.mp hq).1
    have hqP : (q:ℝ)≤P := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hp0.le)
    let _ : NeZero q := ⟨hq0.ne'⟩
    have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq0
    have hac : (a:ℤ).natAbs.Coprime q := by simpa using (mem_filter.mp ha).2
    let β := x-(a:ℝ)/q
    have hβ : |β|≤1/((q:ℝ)*X) := by simpa [β] using mem_majorArc_iff.mp harc
    have hsmall : |β| *H*P^2*q≤1/100 := by
      calc
        _ ≤ (1/((q:ℝ)*X))*(D*P^(1/4:ℝ))*P^2*q := by gcongr
        _ = _ := by
          dsimp [X]
          rw [show (9/4:ℝ)=1/4+2 by norm_num,Real.rpow_add hp0,Real.rpow_two]
          have hpos := Real.rpow_pos_of_pos hp0 (1/4:ℝ)
          field_simp
    have hxβ : x=(a:ℝ)/q+β := by dsimp [β];ring
    by_cases hu : P^(3/4:ℝ)≤q
    · left
      rw [hxβ]
      have hb := hupper (a:ℤ) P (outerWidth r P) β hac hp hH hHP hHd hu hqP hcut hsmall
      push_cast at hb
      exact hb.trans (mul_le_mul_of_nonneg_right ((le_max_left B E).trans (le_max_right ..)) hPpow)
    by_cases hf : middleWidth P q≤|β|
    · left
      rw [hxβ]
      have he := hfar P (outerWidth r P) β q H a hp hq0 hH hac hqP hHP hHd hcut hsmall hf
      push_cast at he
      exact he.trans (mul_le_mul_of_nonneg_right ((le_max_right B E).trans (le_max_right ..)) hPpow)
    · right
      refine ⟨q,mem_Icc.mpr ⟨hq0,Nat.le_floor (le_of_lt (lt_of_not_ge hu))⟩,a,ha,?_⟩
      have ht := abs_le.mp (le_of_lt (lt_of_not_ge hf))
      dsimp [β] at ht
      constructor <;> linarith
  · left
    have hm : x∈minorArcs P X := ⟨⟨hx.1,by linarith [hx.2]⟩,hM⟩
    have hh := hminor P x hp
    norm_num at hh
    apply (hh hm).trans
    exact mul_le_mul_of_nonneg_right (le_max_left ..) hPpow

end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Filter Finset MeasureTheory QuarticDifference QuarticRanges
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

def outerShifts (r : ℕ) (P : ℝ) := ⌈4*(r:ℝ)*P^(1/4:ℝ)⌉₊

/-- A concrete integer shift parameter that works on every sufficiently large scale,
including the stronger shift constraint required by the central dissection. -/
theorem outer_shifts_valid (r : ℕ) (hr : 1≤r) :
    ∀ᶠ P : ℝ in atTop, 1≤P ∧ 0<outerShifts r P ∧ (outerShifts r P:ℝ)≤P^(7/16:ℝ) ∧
      (outerShifts r P:ℝ)≤(4*r+1)*P^(1/4:ℝ) ∧ ⌊cutoff P (outerWidth r P)⌋≤(outerShifts r P:ℤ) := by
  have ht : Tendsto (fun P : ℝ => P^(3/16:ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually_ge_atTop (4*(r:ℝ)+1)] with P hp he
  have hp0 := zero_lt_one.trans_le hp
  have hpow := Real.one_le_rpow hp (by norm_num : (0:ℝ)≤1/4)
  have hr' : (1:ℝ)≤r := by exact_mod_cast hr
  have hceil := Nat.le_ceil (4*(r:ℝ)*P^(1/4:ℝ))
  have hupper := (Nat.ceil_lt_add_one (by positivity : 0≤4*(r:ℝ)*P^(1/4:ℝ))).le
  have hu : (outerShifts r P:ℝ)≤(4*r+1)*P^(1/4:ℝ) := by
    apply hupper.trans
    rw [add_mul,one_mul];linarith
  have hh : 0<outerShifts r P := by
    exact Nat.cast_pos.mp (show (0:ℝ)<(outerShifts r P:ℝ) from (mul_pos (by positivity : 0<4*(r:ℝ)) (Real.rpow_pos_of_pos hp0 _)).trans_le hceil)
  refine ⟨hp,hh,hu.trans ?_,hu,?_⟩
  · calc
      _ ≤ P^(3/16:ℝ)*P^(1/4:ℝ) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by rw [←Real.rpow_add hp0];norm_num
  · have h := cutoff_power hp0 r (13/16)
    norm_num at h
    have hc : ((⌊cutoff P (outerWidth r P)⌋:ℤ):ℝ)≤(outerShifts r P:ℝ) :=
      (Int.floor_le _).trans (h.trans hceil)
    exact_mod_cast hc

/-- Vaughan's one-step quartic mean on actual unequal dyadic blocks. The two
unrestricted sides of the unit circle and all denominators above P^(3/4) are
absorbed into the usual P^(1+ε) tail mean. The remaining term has exactly the
positive-offset radii and the local subtraction used in the central dissection. -/
theorem outer_step_central {ε : ℝ} (hε : 0<ε) (r : ℕ) (hr : 1≤r)
    (C₀ : ℝ) (hC₀ : 0≤C₀) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ P : ℝ in atTop, ∀ Q : Fin r→ℝ, (∀ i,0≤Q i ∧ Q i≤P^(13/16:ℝ)) →
      (∫ x in (0:ℝ)..1,‖quarticSum P x*outerTail Q x‖^2) ≤
        (cardinality P+K*P^(1+ε))*(∫ x in (0:ℝ)..1,‖outerTail Q x‖^2) +
        2*∑ q∈majorArcDenoms (P^(3/4:ℝ)),∑ a∈coprimeResidues q,∫ β in (0:ℝ)..middleWidth P q,
          max 0 (‖shortKernel P (outerWidth r P) ((a:ℝ)/q+β)‖-
            C₀*outerShifts r P*P^(3/4+ε))*‖outerTail Q ((a:ℝ)/q+β)‖^2 := by
  let D := 4*(r:ℝ)+1
  have hD : 1≤D := by dsimp [D];linarith [Nat.cast_nonneg (α:=ℝ) r]
  obtain ⟨C,hC,hcover⟩ := outer_kernel_support hε hD r hr
  let K := max C (C₀*D)
  have hCK : C≤K := le_max_left ..
  refine ⟨K,hC.trans_le hCK,?_⟩
  filter_upwards [outer_shifts_valid r hr] with P hP
  obtain ⟨hp,hH,hHd,hHd',hcut⟩ := hP
  intro Q hQ
  have hp0 := zero_lt_one.trans_le hp
  have hHP : (outerShifts r P:ℝ)≤P := hHd.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (7/16:ℝ)≤1))
  have hcap : C₀*outerShifts r P*P^(3/4+ε)≤K*P^(1+ε) := by
    calc
      _ ≤ C₀*(D*P^(1/4:ℝ))*P^(3/4+ε) := by gcongr
      _ = (C₀*D)*(P^(1/4:ℝ)*P^(3/4+ε)) := by ring
      _ = C₀*D*P^(1+ε) := by rw [←Real.rpow_add hp0,show (1/4:ℝ)+(3/4+ε)=1+ε by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  let J := majorArcDenoms (P^(3/4:ℝ))
  let X := 100*D*P^(9/4:ℝ)
  apply product_positive_arcs Q hp0 hQ J (middleWidth P) (-(1/X)) (K*P^(1+ε)) _ hcap
    (fun _ h => (mem_Icc.mp h).1) (fun _ _ => by dsimp [middleWidth];positivity)
  intro x hx
  exact (hcover P _ hp hH hHP hHd' hcut x hx).imp
    (fun h => h.trans (mul_le_mul_of_nonneg_right hCK (by positivity))) id

end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Filter Finset MeasureTheory QuarticDifference QuarticRanges
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

def arcMass {r : ℕ} (Q : Fin r→ℝ) (P L : ℝ) (q : ℕ) :=
  ∑ a∈coprimeResidues q,∫ β in (0:ℝ)..middleWidth P q,
    max 0 (‖shortKernel P (outerWidth r P) ((a:ℝ)/q+β)‖-L)*‖outerTail Q ((a:ℝ)/q+β)‖^2

theorem arcMass_nonneg {r : ℕ} (Q : Fin r→ℝ) {P : ℝ} (hP : 0≤P) (L : ℝ) (q : ℕ) :
    0≤arcMass Q P L q := by
  apply sum_nonneg; intro a _
  apply intervalIntegral.integral_nonneg (by dsimp [middleWidth];positivity)
  exact fun _ _ => mul_nonneg (le_max_left ..) (sq_nonneg _)

theorem arcMass_antitone {r : ℕ} (Q : Fin r→ℝ) {P : ℝ} (hP : 0≤P) (q : ℕ) :
    Antitone (fun L => arcMass Q P L q) := by
  intro L B hLB
  apply sum_le_sum;intro a _
  let c := fun β : ℝ => (a:ℝ)/q+β
  have hc : Continuous c := continuous_const.add continuous_id
  have hg : Continuous (fun β => shortKernel P (outerWidth r P) (c β)) := by
    simp_rw [kernel_eq_cubic]
    exact continuous_finsetSum _ (fun z _ => continuous_e.comp (hc.mul continuous_const))
  have ht : Continuous (fun β => ‖outerTail Q (c β)‖^2) := by
    apply Continuous.pow _ 2
    apply Continuous.norm
    exact continuous_finsetProd _ (fun _ _ => (continuous_genExpSum _ _ _).comp hc)
  have hi (A : ℝ) : Continuous (fun β => max 0 (‖shortKernel P (outerWidth r P) (c β)‖-A)*‖outerTail Q (c β)‖^2) :=
    (continuous_const.max (hg.norm.sub continuous_const)).mul ht
  apply intervalIntegral.integral_mono_on (by dsimp [middleWidth];positivity) ((hi B).intervalIntegrable ..) ((hi L).intervalIntegrable ..)
  exact fun _ _ => mul_le_mul_of_nonneg_right (max_le_max_left _ (sub_le_sub_left hLB _)) (sq_nonneg _)

def CentralBands {r : ℕ} (Q : ℝ→Fin r→ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ,0<ε → ∃ A B : ℝ,0≤A ∧ 0<B ∧ ∀ᶠ P : ℝ in atTop,
    ∀ S ⊆ majorArcDenoms (P^(3/4:ℝ)), ∀ R : ℕ,0<R → (R:ℝ)≤P^(3/4:ℝ) →
      (∀ q∈S,(R:ℝ)≤q ∧ (q:ℝ)≤2*R) →
      ∑ q∈S,arcMass (Q P) P (A*outerShifts r P*P^(3/4+ε)) q ≤ B*P^(b+ε)

theorem CentralBands.mono {r : ℕ} {Q : ℝ→Fin r→ℝ} {b t : ℝ} (h : CentralBands Q b) (hbt : b≤t) :
    CentralBands Q t := by
  intro ε hε
  obtain ⟨A,B,hA,hB,hs⟩ := h ε hε
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [hs,eventually_ge_atTop (1:ℝ)] with P hs hp
  intro S hS R hR hRU hwin
  exact (hs S hS R hR hRU hwin).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp (by linarith)) hB.le)

/-- Replacing each integer band scale R by P^c preserves the full clipped top
band, including the endpoints R=1 and R=P^(3/4). -/
theorem centralBands_of_exponent_windows {r : ℕ} {Q : ℝ→Fin r→ℝ} {b : ℝ}
    (h : ∀ ε : ℝ,0<ε → ∃ A B : ℝ,0≤A ∧ 0<B ∧ ∀ᶠ P : ℝ in atTop,
      ∀ c : ℝ,0≤c → c≤3/4 → ∀ S⊆majorArcDenoms (P^(3/4:ℝ)),
        (∀ q∈S,P^c≤q ∧ (q:ℝ)≤2*P^c) →
        ∑ q∈S,arcMass (Q P) P (A*outerShifts r P*P^(3/4+ε)) q≤B*P^(b+ε)) :
    CentralBands Q b := by
  intro ε hε
  obtain ⟨A,B,hA,hB,hs⟩ := h ε hε
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),hs] with P hp hs
  intro S hS R hR hRU hwin
  have hR0 : 0<(R:ℝ) := Nat.cast_pos.mpr hR
  have hR1 : (1:ℝ)≤R := by exact_mod_cast hR
  let c := Real.logb P R
  have hpow : P^c=R := Real.rpow_logb (zero_lt_one.trans hp) hp.ne' hR0
  exact hs c (Real.logb_nonneg hp hR1) ((Real.logb_le_iff_le_rpow hp hR0).mpr hRU)
    S hS (by simpa only [hpow] using hwin)

/-- The logarithmically many central dyadic bands and the entire complementary
part of the circle produce a one-step bound on the actual moment. -/
theorem outer_step_bands {r : ℕ} (hr : 1≤r) (Q : ℝ→Fin r→ℝ) (t : ℝ)
    (hQ : ∀ᶠ P : ℝ in atTop,∀ i,0≤Q P i ∧ Q P i≤P^(13/16:ℝ))
    (ht : ∀ η : ℝ,0<η → ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop,
      (∫ x in (0:ℝ)..1,‖outerTail (Q P) x‖^2)≤C*P^(t+η))
    (hb : CentralBands Q (1+t)) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop,
      (∫ x in (0:ℝ)..1,‖quarticSum P x*outerTail (Q P) x‖^2)≤C*P^(1+t+ε) := by
  let η := ε/2
  have hη : 0<η := by dsimp [η];positivity
  obtain ⟨A,B,hA,hB,hb'⟩ := hb η hη
  obtain ⟨D,hD,hd⟩ := ht η hη
  obtain ⟨K,hK,hk⟩ := outer_step_central hη r hr A hA
  let L := 1+(8+3/η)/Real.log 2
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0<L := by dsimp [L]; positivity
  refine ⟨(2+K)*D+2*(L*B),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hQ,hb',hd,hk] with P hp hQ hb ht hk
  have hp0 := zero_lt_one.trans_le hp
  let U := P^(3/4:ℝ)
  let J := majorArcDenoms U
  let m := arcMass (Q P) P (A*outerShifts r P*P^(3/4+η))
  have hu : U≤P := by simpa [U] using Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (3/4:ℝ)≤1)
  have hP3 : P≤P^3 := by nlinarith only [hp,sq_nonneg (P-1),mul_nonneg (sq_nonneg (P-1)) hp0.le]
  have hlog := QuarticDavenport.layer_bound hη ⌊U⌋₊ hp
    (show (⌊U⌋₊:ℝ)≤8*P^3 by calc
      _ ≤ U := Nat.floor_le (by dsimp [U];positivity)
      _ ≤ P := hu
      _ ≤ _ := by linarith)
  have hsum : (∑ q∈J,m q)≤(L*B)*P^(1+t+ε) := by
    have hs := QuarticKumchev.dyadic_fibre_sum (T:=J) (U:=U) (g:=fun n : ℕ => (n:ℝ))
      (f:=m) (show 0≤B*P^(1+t+η) by positivity) (fun n hn =>
        ⟨by exact_mod_cast (mem_Icc.mp hn).1,(Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by dsimp [U];positivity))⟩) hb
    apply hs.trans
    calc
      _ ≤ (L*P^η)*(B*P^(1+t+η)) := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = (L*B)*(P^η*P^(1+t+η)) := by ring
      _ = _ := by rw [←Real.rpow_add hp0,show η+(1+t+η)=1+t+ε by dsimp [η];ring]
  have hdi : cardinality P+K*P^(1+η)≤(2+K)*P^(1+η) := by
    have hp' : P≤P^(1+η) := by simpa using Real.rpow_le_rpow_of_exponent_le hp (show (1:ℝ)≤1+η by linarith)
    rw [add_mul]
    linarith only [(dyadic_card_bounds hp).2,hp']
  have hm : (cardinality P+K*P^(1+η))*(∫ x in (0:ℝ)..1,‖outerTail (Q P) x‖^2) ≤
      (2+K)*D*P^(1+t+ε) := by
    apply (mul_le_mul hdi ht (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)) (by positivity)).trans_eq
    calc
      _ = (2+K)*D*(P^(1+η)*P^(t+η)) := by ring
      _ = _ := by rw [←Real.rpow_add hp0,show 1+η+(t+η)=1+t+ε by dsimp [η];ring]
  apply (hk _ hQ).trans
  change _+2*(∑ q∈J,m q)≤_
  linarith only [hm,hsum]

end KawadaWooley.QuarticOuterArcs
end
end
