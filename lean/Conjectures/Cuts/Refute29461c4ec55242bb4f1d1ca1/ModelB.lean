import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.ModelA

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Unconditional773/Model.lean (second part). Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/

/-! ## ModelPart -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Exact valuation strata for every prime of the modulus, including 2. -/

def Part (d m u : ℕ) :=
  0 < u ∧ u.primeFactors ⊆ d.primeFactors ∧ ∃ c : ℕ, m = u*c ∧ c.Coprime d

namespace Part

variable {d m u v : ℕ}

theorem dvd (h : Part d m u) : u ∣ m := by
  obtain ⟨c,he,_⟩ := h.2.2
  exact ⟨c,he⟩

theorem pos (hd : 1 < d) (h : Part d m u) : 0 < m := by
  obtain ⟨c,rfl,hc⟩ := h.2.2
  apply Nat.mul_pos h.1
  by_contra! h'
  rw [show c = 0 by omega,Nat.coprime_zero_left] at hc
  omega

theorem exists_of_pos (hd : 0 < d) (hm : 0 < m) : ∃ u, Part d m u := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hc : m.Coprime d
    · exact ⟨1,by decide,by simp,m,by simp,hc⟩
    have hx : ∃ p, Nat.Prime p ∧ p ∣ m ∧ p ∣ d := by
      by_contra! h
      exact hc (Nat.coprime_of_dvd h)
    obtain ⟨p,hp,⟨a,ha⟩,hdp⟩ := hx
    have ha' : 0 < a := Nat.pos_of_dvd_of_pos ⟨p,ha.trans (mul_comm _ _)⟩ hm
    have hl : a < m := by
      rw [ha]
      exact lt_mul_of_one_lt_left ha' hp.one_lt
    obtain ⟨u,hu,hf,c,he,hc⟩ := ih a hl ha'
    refine ⟨p*u,Nat.mul_pos hp.pos hu,?_,c,by rw [ha,he,mul_assoc],hc⟩
    intro q hq
    obtain ⟨hq',hq'',_⟩ := Nat.mem_primeFactors.mp hq
    rcases hq'.dvd_mul.mp hq'' with h|h
    · exact hq'.mem_primeFactors (h.trans hdp) hd.ne'
    · exact hf (hq'.mem_primeFactors h hu.ne')

theorem dominates (h : Part d m u) (hv : 0 < v) (hf : v.primeFactors ⊆ d.primeFactors)
    (hdiv : v ∣ m) : v ∣ u := by
  obtain ⟨c,he,hc⟩ := h.2.2
  rw [he] at hdiv
  have hcop : v.Coprime c := by
    refine Nat.coprime_of_dvd fun p hp hvp hcp => ?_
    have hdp := (Nat.mem_primeFactors.mp (hf (hp.mem_primeFactors hvp hv.ne'))).2.1
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hcp hdp hc
  exact hcop.dvd_of_dvd_mul_right hdiv

theorem unique (h : Part d m u) (h' : Part d m v) : u = v :=
  Nat.dvd_antisymm (h'.dominates h.1 h.2.1 h.dvd) (h.dominates h'.1 h'.2.1 h'.dvd)

theorem modEq {m' : ℕ} (h : Part d m u) (he : m ≡ m' [MOD d*u]) : Part d m' u := by
  refine ⟨h.1,h.2.1,?_⟩
  obtain ⟨b,hb⟩ := (he.dvd_iff (dvd_mul_left u d)).mp h.dvd
  obtain ⟨a,ha,hc⟩ := h.2.2
  rw [ha,hb,mul_comm d] at he
  have h' := Nat.ModEq.mul_left_cancel' h.1.ne' he
  exact ⟨b,hb,h'.gcd_eq.symm.trans hc⟩

theorem supported {e a : ℕ} (he : 0 < d) (ha : Part e m a)
    (hed : e ∣ d) (h : Part d m u) : a ∣ u :=
  h.dominates ha.1 (ha.2.1.trans (Nat.primeFactors_mono hed he.ne')) ha.dvd

end Part

theorem equivalent.norm_eq {d : ℕ} {s t : Label} (h : equivalent d s t) :
    number s ≡ number t [MOD d] := by
  rw [← Int.natCast_modEq_iff,number_input,number_input,modulus_int,modulus_int]
  exact (h.xy.1.pow 2).add (h.xy.2.pow 2)

theorem equivalent.part {d u : ℕ} {s t : Label} (h : equivalent (d*u) s t) :
    Part d (number s) u ↔ Part d (number t) u :=
  ⟨fun h' => h'.modEq h.norm_eq,fun h' => h'.modEq h.norm_eq.symm⟩


end IndependentPowerAudit.Model

end

end

/-! ## ModelMasks -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Arithmetic factors are truncated only after choosing their common
   projection. The two expectations have the same valuation mask. -/

open Classical in
def mask (d u : ℕ) (F : Test) : Test := fun s => if Part d (number s) u then F s else 0

def pieces (d : ℕ) (F : Test) (i : ℕ) := mask d (i+1) F

open Classical in
theorem pieces_bound {F : Test} (hf : ∀ s, ‖F s‖ ≤ 1) {d : ℕ} (hd : 0 < d) (n : ℕ)
    (s : Label) :
    ‖F s - ∑ i ∈ range ⌊Rscale n^100⌋₊, pieces d F i s‖ ≤
      (if tail n d s then (1:ℝ) else 0) := by
  classical
  by_cases hx : ∃ i ∈ range ⌊Rscale n^100⌋₊, Part d (number s) (i+1)
  · obtain ⟨i,hi,h⟩ := hx
    rw [sum_eq_single_of_mem i hi]
    · rw [pieces,mask,ite_eq_left h,sub_self,norm_zero]
      split <;> norm_num
    · intro j _ hj
      exact ite_eq_right (fun h' : Part d (number s) (j+1) =>
        hj (Nat.succ.inj (h'.unique h)))
  · have htail : tail n d s := by
      by_cases hz : number s = 0
      · exact .inl hz
      obtain ⟨u,h⟩ := Part.exists_of_pos hd (Nat.pos_of_ne_zero hz)
      refine .inr ⟨u,h.dvd,h.2.1,?_⟩
      by_contra! he
      have hu := h.1
      have hle := Nat.le_floor he
      exact hx ⟨u-1,mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel hu]⟩
    have he : ∀ i ∈ range ⌊Rscale n^100⌋₊, pieces d F i s = 0 := by
      intro i hi
      exact ite_eq_right (fun h => hx ⟨i,hi,h⟩)
    rw [sum_eq_zero he,sub_zero,ite_eq_left htail]
    exact hf s

theorem pieces_approx : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ Rscale n^80000 →
    ∀ F : Test, (∀ s, ‖F s‖ ≤ 1) → approx n F ⌊Rscale n^100⌋₊ (pieces d F) := by
  classical
  filter_upwards [empirical_tail,detection_scales] with n ht hr
  intro d hd hd' F hf
  have hp : 0 < Rscale n := by linarith only [hr.1]
  have h := ht d hd hd' ((sample n).filter (tail n d)) (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2)
  unfold approx average tailBudget
  by_cases hs : (sample n).card = 0
  · simp [hs]; positivity
  have hs' : (0:ℝ) < (sample n).card := by exact_mod_cast Nat.pos_of_ne_zero hs
  refine (div_le_div_of_nonneg_right (sum_le_sum (s := sample n)
    (fun s _ => pieces_bound hf hd n s)) hs'.le).trans ?_
  rw [sum_boole,div_le_iff₀ hs',inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact h

def joint (r t : Residue) := 2*r.d*t.d
def prec (d u : ℕ) := 4*d*u^2

theorem joint_pos (r t : Residue) : 1 < joint r t := by
  have h := Nat.mul_pos r.pos t.pos
  rw [joint,mul_assoc]
  omega

theorem joint_left (r t : Residue) : 2*r.d ∣ joint r t := dvd_mul_right _ _
theorem joint_right (r t : Residue) : 2*t.d ∣ joint r t := by
  rw [joint,mul_right_comm]
  exact dvd_mul_right _ _

theorem prec_dvd (d u : ℕ) : d*u ∣ prec d u := by
  exact ⟨4*u,by rw [prec]; ring⟩

def Precise (W : FiniteProjection) :=
  ∀ r : Residue, ∀ d u : ℕ, 2*r.d ∣ d → ∀ z z' : Pair,
    Part d (modulus z) u → z.1 ≡ z'.1 [ZMOD (prec d u:ℤ)] →
      z.2 ≡ z'.2 [ZMOD (prec d u:ℤ)] → W.P r z = W.P r z'

def Exact (W : FiniteProjection) :=
  ∀ r t : Residue, ∀ u : ℕ, 0 < u → ∀ q : Fraction,
    modMean (q.d * prec (joint r t) u) (twist q (mask (joint r t) u (orig r t))) =
      modMean (q.d * prec (joint r t) u) (twist q (mask (joint r t) u (W.out r t)))

theorem mask_finite {d u : ℕ} {G : Test} (hn : ∀ s, ‖G s‖ ≤ 1)
    (hp : ∀ s t, Part d (number s) u → equivalent (prec d u) s t → G s = G t) :
    finiteTest (prec d u) (mask d u G) := by
  classical
  constructor
  · intro s
    rw [mask]
    split
    · exact hn _
    · simp
  intro s t h
  rw [mask,mask]
  have h' := (h.shrink (prec_dvd d u)).part
  by_cases hs : Part d (number s) u
  · rw [ite_eq_left hs,ite_eq_left (h'.mp hs),hp _ _ hs h]
  · rw [ite_eq_right hs,ite_eq_right (mt h'.mpr hs)]

theorem orig_norm (r t : Residue) (s : Label) : ‖orig r t s‖ ≤ 1 := by
  simp [orig,Residue.eval_norm]

theorem out_norm (W : FiniteProjection) (r t : Residue) (s : Label) :
    ‖W.out r t s‖ ≤ 1 := by
  rw [FiniteProjection.out,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.bound _ _)).trans (W.bound _ _)

theorem orig_finite (r t : Residue) (u : ℕ) :
    finiteTest (prec (joint r t) u) (mask (joint r t) u (orig r t)) := by
  refine mask_finite (orig_norm _ _) ?_
  intro a b _ h
  have h₀ := (h.shrink (prec_dvd _ _)).shrink (dvd_mul_right (joint r t) u)
  have h₁ := (h₀.shrink ((dvd_mul_left r.d 2).trans (joint_left r t))).xy
  have h₂ := (h₀.shrink ((dvd_mul_left t.d 2).trans (joint_right r t))).uv
  rw [orig,orig,r.periodic _ _ _ _ h₁.1 h₁.2,t.periodic _ _ _ _ h₂.1 h₂.2]

theorem out_finite {W : FiniteProjection} (hp : Precise W) (r t : Residue) (u : ℕ) :
    finiteTest (prec (joint r t) u) (mask (joint r t) u (W.out r t)) := by
  refine mask_finite (out_norm _ _ _) ?_
  intro a b ha h
  rw [number_input] at ha
  rw [FiniteProjection.out,FiniteProjection.out,
    hp _ _ _ (joint_left r t) _ (b.x,b.y) ha h.xy.1 h.xy.2,
    hp _ _ _ (joint_right r t) _ (b.x,b.y) ha h.xy.1 h.xy.2]


end IndependentPowerAudit.Model

end

end

/-! ## ModelAssembly -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Finish arithmetic transfer from the exact finite identity and the
   residue-only discrepancy estimate shared with the real comparison. -/

theorem joint_bound {n : ℕ} (hr : 100 ≤ Rscale n) {r t : Residue}
    (h₁ : (r.d:ℝ) ≤ Rscale n^30000) (h₂ : (t.d:ℝ) ≤ Rscale n^30000) :
    (joint r t:ℝ) ≤ Rscale n^60001 := by
  rw [joint,mul_assoc]
  push_cast
  refine (mul_le_mul (show 2 ≤ Rscale n by linarith only [hr])
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add,← pow_succ']

theorem prec_bound {n d u : ℕ} (hr : 100 ≤ Rscale n)
    (hd : (d:ℝ) ≤ Rscale n^60001) (hu : (u:ℝ) ≤ Rscale n^100) :
    (prec d u:ℝ) ≤ Rscale n^80100 := by
  unfold prec
  push_cast
  refine (mul_le_mul (mul_le_mul (show 4 ≤ Rscale n by linarith only [hr])
    hd (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) hu 2)
    (by positivity) (by positivity)).trans ?_
  rw [← pow_succ',← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by linarith only [hr]) (by decide)

theorem modMean_compare {n d : ℕ} (hr : 100 ≤ Rscale n) (hl : residueLaw n)
    (hd : 0 < d) (hd' : (d:ℝ) ≤ Rscale n^300100)
    {F G : Test} (hf : finiteTest d F) (hg : finiteTest d G)
    (he : modMean d F = modMean d G) :
    ‖E n F - E n G‖ ≤ tiny n := by
  have h₁ := hl d hd hd' F hf
  have h₂ := hl d hd hd' G hg
  rw [he] at h₁
  rw [norm_sub_rev] at h₂
  refine (by_two h₁ h₂).trans ?_
  rw [← two_mul,tiny,← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  have hten : 2 ≤ Rscale n^10 := (show 2 ≤ Rscale n by linarith only [hr]).trans
    (le_self_pow₀ (by linarith only [hr]) (by decide))
  exact (mul_le_mul_of_nonneg_right hten (by positivity)).trans_eq (by rw [← pow_add])

theorem arithmetic_of_exact {W : FiniteProjection} (hp : Precise W) (he : Exact W) :
    ∀ᶠ n : ℕ in atTop, residueLaw n → Arithmetic n W := by
  filter_upwards [pieces_approx,detection_scales] with n ha hr
  intro hl r t h₁ h₂
  have hR := hr.1
  have hd := joint_bound hR h₁ h₂
  have hd' := hd.trans (pow_le_pow_right₀ (by linarith only [hR]) (by decide : 60001 ≤ 80000))
  have hpos : 0 < joint r t := Nat.zero_lt_of_lt (joint_pos r t)
  refine ⟨⟨⌊Rscale n^100⌋₊,Nat.floor_le (by positivity),
    pieces (joint r t) (orig r t),pieces (joint r t) (W.out r t),
    ha _ hpos hd' _ (orig_norm r t),ha _ hpos hd' _ (out_norm W r t),?_⟩⟩
  intro i hi
  have hu : ((i+1:ℕ):ℝ) ≤ Rscale n^100 :=
    (Nat.cast_le.mpr (mem_range.mp hi)).trans (Nat.floor_le (by positivity))
  have hm := prec_bound hR hd hu
  have hm' : 0 < prec (joint r t) (i+1) := by unfold prec; positivity
  refine ⟨_,hm',hm,orig_finite _ _ _,out_finite hp _ _ _,?_⟩
  intro q hq
  have hm'' : ((q.d * prec (joint r t) (i+1):ℕ):ℝ) ≤ Rscale n^300100 := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hq hm (by positivity) (by positivity)).trans_eq (by rw [← pow_add])
  exact modMean_compare hR hl (Nat.mul_pos q.pos hm') hm'' ((orig_finite r t _).twist q)
    ((out_finite hp r t _).twist q) (he r t _ (Nat.succ_pos i) q)

theorem model_of_exact (realLaw : ∀ᶠ n : ℕ in atTop, ∃ L : Angles, Angular n L)
    (mixed : ∀ᶠ n : ℕ in atTop, residueLaw n)
    (finite : ∃ W : FiniteProjection, Precise W ∧ Exact W) : ModelGoal := by
  obtain ⟨W,hp,he⟩ := finite
  apply model_of_laws realLaw
  filter_upwards [mixed,arithmetic_of_exact hp he] with n h₁ h₂ using ⟨W,h₂ h₁⟩


end IndependentPowerAudit.Model

end

end

/-! ## ModelBasis -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Elementary linear algebra for the determinant counting argument. -/

namespace Columns

abbrev V (R : Type*) := R × R
abbrev M (R : Type*) := V R × V R

variable {R : Type*} [CommRing R]

def wedge (v w : V R) := v.1*w.2 - v.2*w.1
def pair (v w : V R) := v.1*w.1 + v.2*w.2
def scale (a : R) (v : V R) : V R := (a*v.1,a*v.2)
def shear (v w : V R) (a : R) : V R := (v.1+a*w.1,v.2+a*w.2)
def primitive (v : V R) := IsCoprime v.1 v.2

theorem wedge_swap (v w : V R) : wedge v w = -wedge w v := by
  unfold wedge
  ring

theorem wedge_shear (v w z : V R) (a : R) :
    wedge v (shear w z a) = wedge v w + a*wedge v z := by
  unfold wedge shear
  dsimp
  ring

theorem wedge_scale (v w : V R) (a : R) : wedge v (scale a w) = a*wedge v w := by
  simp only [wedge,scale]
  ring

theorem shear_det (v w : V R) (a : R) : wedge (shear v w a) w = wedge v w := by
  simp only [wedge,shear]
  ring

theorem shear_cancel (v w : V R) (a : R) : shear (shear v w a) w (-a) = v := by
  apply Prod.ext <;> simp [shear]

theorem shear_cancel' (v w : V R) (a : R) : shear (shear v w (-a)) w a = v := by
  simpa using shear_cancel v w (-a)

structure Basis (R : Type*) [CommRing R] where
  c : V R
  p : V R
  norm : pair p c = 1

namespace Basis

def unpack (B : Basis R) (z : V R) : V R :=
  (z.1*B.c.1-z.2*B.p.2, z.1*B.c.2+z.2*B.p.1)

def pack (B : Basis R) (v : V R) : V R := (pair B.p v,wedge B.c v)

theorem from_to (B : Basis R) (v : V R) : B.unpack (B.pack v) = v := by
  have h := B.norm
  unfold pair at h
  apply Prod.ext <;> simp only [unpack,pack,wedge,pair]
  · linear_combination v.1 * h
  · linear_combination v.2 * h

theorem to_from (B : Basis R) (z : V R) : B.pack (B.unpack z) = z := by
  have h := B.norm
  unfold pair at h
  apply Prod.ext <;> simp only [unpack,pack,wedge,pair]
  · linear_combination z.1 * h
  · linear_combination z.2 * h

def coordinates (B : Basis R) : V R ≃ V R :=
  ⟨B.pack,B.unpack,B.from_to,B.to_from⟩

theorem to_pair (B : Basis R) (z : V R) : pair B.p (B.unpack z) = z.1 :=
  congrArg Prod.fst (B.to_from z)

theorem to_wedge (B : Basis R) (z : V R) : wedge B.c (B.unpack z) = z.2 :=
  congrArg Prod.snd (B.to_from z)

theorem primitive_to (B : Basis R) (v : V R) (hv : primitive v) : primitive (B.pack v) := by
  obtain ⟨a,b,h⟩ := hv
  refine ⟨a*B.c.1+b*B.c.2,b*B.p.1-a*B.p.2,?_⟩
  calc
    _ = a*(B.unpack (B.pack v)).1 + b*(B.unpack (B.pack v)).2 := by simp only [unpack]; ring
    _ = _ := by rw [B.from_to,h]

theorem primitive_from (B : Basis R) (v : V R) (hv : primitive (B.pack v)) : primitive v := by
  obtain ⟨a,b,h⟩ := hv
  refine ⟨a*B.p.1-b*B.c.2,a*B.p.2+b*B.c.1,?_⟩
  simp only [pack,pair,wedge] at h
  linear_combination h

theorem identity (B : Basis R) (v w : V R) :
    wedge v w = (B.pack v).1 * wedge B.c w - (B.pack v).2 * pair B.p w := by
  calc
    _ = wedge (B.unpack (B.pack v)) w := by rw [B.from_to]
    _ = _ := by simp only [unpack,wedge,pair]; ring

end Basis

def basisOf (v : V R) (h : primitive v) : Basis R :=
  ⟨v,(h.choose,h.choose_spec.choose),h.choose_spec.choose_spec⟩

theorem proportional {v : V R} (hv : primitive v) (w : V R) :
    wedge v w = 0 ↔ ∃! a : R, scale a v = w := by
  let B := basisOf v hv
  constructor
  · intro hw
    refine ⟨pair B.p w,?_,?_⟩
    · have h := B.from_to w
      change wedge B.c w = 0 at hw
      simp only [Basis.unpack,Basis.pack,hw,zero_mul,sub_zero,add_zero] at h
      exact h
    · intro a ha
      rw [← ha]
      have h : pair B.p v = 1 := B.norm
      simp only [pair,scale] at h ⊢
      linear_combination -a*h
  · rintro ⟨a,ha,_⟩
    rw [← ha,wedge_scale]
    simp [wedge,mul_comm]


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelShape -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Count the primitive rank-one presentations of a normalized matrix without
   splitting the modulus. The shear chooses one primitive column. -/

namespace Columns

variable {R : Type*} [CommRing R]

def outer (z : M R) : M R := (scale z.2.1 z.1,scale z.2.2 z.1)
def times (g : R) (C : M R) : M R := (scale g C.1,scale g C.2)
def det (C : M R) := wedge C.1 C.2
def tangent (C T : M R) := wedge C.1 T.2 + wedge T.1 C.2
def valid (C : M R) (z : V R) := primitive z ∧ wedge z C.1 = 0 ∧ wedge z C.2 = 0
def factors (C z : M R) := primitive z.1 ∧ outer z = C
def confined (g : R) := ∀ u v : R, g*v = 0 → primitive (u,v) → IsUnit u
abbrev Present (C : M R) := {z : M R // factors C z}
abbrev Ann (g : R) := {v : R // g*v = 0}
abbrev UnitsIn (R : Type*) [CommRing R] := {u : R // IsUnit u}

theorem factors_iff {C : M R} {v : V R} :
    valid C v ↔ ∃! w : V R, factors C (v,w) := by
  constructor
  · rintro ⟨hv,h₁,h₂⟩
    obtain ⟨a,ha,ha'⟩ := (proportional hv _).mp h₁
    obtain ⟨b,hb,hb'⟩ := (proportional hv _).mp h₂
    refine ⟨(a,b),⟨hv,Prod.ext ha hb⟩,?_⟩
    intro w hw
    exact Prod.ext (ha' _ (congrArg Prod.fst hw.2)) (hb' _ (congrArg Prod.snd hw.2))
  · rintro ⟨w,⟨hv,h⟩,_⟩
    refine ⟨hv,?_,?_⟩
    · rw [← h]
      simp only [outer,wedge,scale]
      ring
    · rw [← h]
      simp only [outer,wedge,scale]
      ring

def presentation (C : M R) : Present C ≃ {v : V R // valid C v} := by
  let slopeOf (z : Present C) : {v : V R // valid C v} := ⟨z.val.1,by
    obtain ⟨⟨v,w⟩,h⟩ := z
    change valid C v
    obtain ⟨hv,h'⟩ := h
    refine ⟨hv,?_,?_⟩ <;> rw [← h'] <;> simp only [outer,wedge,scale] <;> ring⟩
  apply Equiv.ofBijective slopeOf
  constructor
  · intro a b h
    have he : a.val.1 = b.val.1 := congrArg Subtype.val h
    have hu := factors_iff.mp (slopeOf a).property
    have hb := b.property
    change factors C (b.val.1,b.val.2) at hb
    rw [← he] at hb
    exact Subtype.ext (Prod.ext he (hu.unique a.property hb))
  · intro v
    obtain ⟨w,hw,_⟩ := factors_iff.mp v.property
    exact ⟨⟨(v.val,w),hw⟩,rfl⟩

structure Shape (R : Type*) [CommRing R] where
  C : M R
  t : R
  B : Basis R
  basis : B.c = shear C.1 C.2 t

namespace Shape

theorem valid_iff (S : Shape R) {g : R} (hg : confined g) (v : V R) :
    valid (times g S.C) v ↔
      (IsUnit (S.B.pack v).1 ∧ g*(S.B.pack v).2 = 0) ∧ g*det S.C = 0 := by
  have hw : g*(S.B.pack v).2 = -(g*wedge v S.C.1 + S.t*(g*wedge v S.C.2)) := by
    rw [Basis.pack]
    simp only [S.basis,wedge_swap (shear _ _ _),wedge_shear]
    ring
  have h₂ (hz : g*(S.B.pack v).2 = 0) :
      g*wedge v S.C.2 = (S.B.pack v).1*(g*det S.C) := by
    rw [S.B.identity v S.C.2,det,S.basis,shear_det]
    linear_combination -pair S.B.p S.C.2 * hz
  simp only [valid,times,wedge_scale]
  constructor
  · rintro ⟨hv,hx,hy⟩
    have hz : g*(S.B.pack v).2 = 0 := by rw [hw,hx,hy]; ring
    have hu : IsUnit (S.B.pack v).1 := hg _ _ hz (S.B.primitive_to v hv)
    exact ⟨⟨hu,hz⟩,hu.mul_left_cancel (by rw [mul_zero,← h₂ hz,hy])⟩
  · rintro ⟨⟨hu,hz⟩,hd⟩
    have hy : g*wedge v S.C.2 = 0 := by rw [h₂ hz,hd,mul_zero]
    refine ⟨S.B.primitive_from v ?_,?_,hy⟩
    · obtain ⟨a,ha⟩ := isUnit_iff_exists_inv'.mp hu
      exact ⟨a,0,by rw [ha,zero_mul,add_zero]⟩
    · rw [hw,hy,mul_zero,add_zero,neg_eq_zero] at hz
      exact hz

def presentEquiv (S : Shape R) {g : R} (hg : confined g) (hd : g*det S.C = 0) :
    Present (times g S.C) ≃ UnitsIn R × Ann g :=
  (presentation _).trans ((Equiv.subtypeEquiv S.B.coordinates
    (p := valid (times g S.C)) (q := fun v : V R => IsUnit v.1 ∧ g*v.2 = 0)
    (fun v => by rw [S.valid_iff hg, and_iff_left hd]; rfl)).trans
      (Equiv.subtypeProdEquivProd (α := R) (β := R) (p := IsUnit) (q := fun v => g*v = 0)))

theorem noPresentation (S : Shape R) {g : R} (hg : confined g) (hd : g*det S.C ≠ 0) :
    IsEmpty (Present (times g S.C)) :=
  ⟨fun z => hd (((S.valid_iff hg _).mp ((presentation _) z).property).2)⟩

end Shape


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelTangent -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Linearize the determinant on the next residue layer. Its derivative
   in the chosen basis is the projection to one scalar coordinate. -/

namespace Columns

variable {R : Type*} [CommRing R]

abbrev LinearLift (C : M R) (e : R) := {T : M R // tangent C T = e}

theorem tangent_times (C T : M R) (g : R) : tangent (times g C) T = g*tangent C T := by
  simp only [tangent,times,wedge,scale]
  ring

theorem det_times (C : M R) (g : R) : det (times g C) = g^2*det C := by
  simp only [det,times,wedge,scale]
  ring

namespace Shape

def first (S : Shape R) (T : M R) := shear T.1 T.2 S.t
def rest (S : Shape R) (z : R × V R × R) := S.B.unpack (z.2.2,z.1-wedge z.2.1 S.C.2)

theorem diff_formula (S : Shape R) (T : M R) :
    tangent S.C T = wedge S.B.c T.2 + wedge (S.first T) S.C.2 := by
  simp only [S.basis,first,shear,tangent,wedge]
  ring

def unravel (S : Shape R) : M R ≃ R × V R × R where
  toFun T := (tangent S.C T,S.first T,pair S.B.p T.2)
  invFun z := (shear z.2.1 (S.rest z) (-S.t), S.rest z)
  left_inv T := by
    have h : S.rest (tangent S.C T,S.first T,pair S.B.p T.2) = T.2 := by
      simp only [rest,S.diff_formula,add_sub_cancel_right]
      exact S.B.from_to _
    simp only [h]
    simp only [first,shear_cancel,Prod.mk.eta]
  right_inv z := by
    have h : S.first (shear z.2.1 (S.rest z) (-S.t), S.rest z) = z.2.1 :=
      shear_cancel' _ _ _
    simp only [S.diff_formula,h]
    simp only [rest,Basis.to_wedge,Basis.to_pair,sub_add_cancel,Prod.mk.eta]

def linearEquiv (S : Shape R) (g e : R) :
    LinearLift (times g S.C) (g*e) ≃ Ann g × (V R × R) :=
  (Equiv.subtypeEquiv (S.unravel.trans (Equiv.prodCongr (Equiv.subRight e) (Equiv.refl _)))
    (p := fun T => tangent (times g S.C) T = g*e)
    (q := fun z : R × V R × R => g*z.1 = 0)
    (fun T => by
      change _ ↔ g*(tangent S.C T - e) = 0
      rw [tangent_times,mul_sub,sub_eq_zero])).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (α := R) (β := V R × R) (p := fun z => g*z = 0))

theorem count [Finite R] (S : Shape R) {g : R} (hg : confined g) {e : R}
    (he : g ∣ e ↔ g*det S.C = 0) :
    Nat.card (Present (times g S.C)) * Nat.card R^3 =
      Nat.card (LinearLift (times g S.C) e) * Nat.card (UnitsIn R) := by
  by_cases hd : g*det S.C = 0
  · obtain ⟨u,rfl⟩ := he.mpr hd
    rw [Nat.card_congr (S.presentEquiv hg hd),Nat.card_congr (S.linearEquiv g u)]
    simp only [V,Nat.card_prod]
    ring
  · have := S.noPresentation hg hd
    have : IsEmpty (LinearLift (times g S.C) e) := by
      refine ⟨fun z => hd (he.mp ⟨tangent S.C z.val,?_⟩)⟩
      rw [← tangent_times,z.property]
    simp

end Shape


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelReduce -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Reduction to a residue ring and its primitive vectors. -/

namespace Columns

variable {m : ℕ}

def mapV {R A : Type*} (f : R → A) (v : V R) : V A := (f v.1,f v.2)
def mapM {R A : Type*} (f : R → A) (C : M R) : M A := (mapV f C.1,mapV f C.2)
def redV (m : ℕ) (v : Pair) : V (ZMod m) := mapV (fun i : ℤ => (i:ZMod m)) v
def redM (m : ℕ) (C : M ℤ) : M (ZMod m) := mapM (fun i : ℤ => (i:ZMod m)) C
def repV (v : V (ZMod m)) : Pair := mapV (fun a : ZMod m => (a.val:ℤ)) v
def repM (C : M (ZMod m)) : M ℤ := mapM (fun a : ZMod m => (a.val:ℤ)) C

@[simp] theorem red_repV [NeZero m] (v : V (ZMod m)) : redV m (repV v) = v := by
  simp [redV,repV,mapV]

@[simp] theorem red_repM [NeZero m] (C : M (ZMod m)) : redM m (repM C) = C := by
  simp [redM,repM,mapM,mapV]

@[simp] theorem red_outer (m : ℕ) (z : M ℤ) : redM m (outer z) = outer (redM m z) := by
  simp [redM,mapM,mapV,outer,scale]

@[simp] theorem red_det (m : ℕ) (C : M ℤ) : det (redM m C) = ((det C:ℤ):ZMod m) := by
  simp [redM,mapM,mapV,det,wedge]

@[simp] theorem red_tangent (m : ℕ) (C T : M ℤ) :
    tangent (redM m C) (redM m T) = ((tangent C T:ℤ):ZMod m) := by
  simp [redM,mapM,mapV,tangent,wedge]

@[simp] theorem red_times (m : ℕ) (g : ℤ) (C : M ℤ) :
    redM m (times g C) = times (g:ZMod m) (redM m C) := by
  simp [redM,mapM,mapV,times,scale]

@[simp] theorem red_shear (m : ℕ) (x y : Pair) (a : ℤ) :
    redV m (shear x y a) = shear (redV m x) (redV m y) (a:ZMod m) := by
  simp [redV,mapV,shear]

theorem red_zero (m : ℕ) (a : ℤ) : (a:ZMod m) = 0 ↔ (m:ℤ) ∣ a :=
  CharP.intCast_eq_zero_iff (ZMod m) m a

theorem red_primitive (m : ℕ) (v : Pair) :
    primitive (redV m v) ↔ (content v).Coprime m := by
  change IsCoprime (v.1:ZMod m) (v.2:ZMod m) ↔ (Int.gcd v.1 v.2).Coprime m
  rw [← ZMod.isUnit_iff_coprime]
  constructor
  · intro h
    have hx : ((Int.gcd v.1 v.2):ZMod m) ∣ (v.1:ZMod m) := by
      simpa using (map_dvd (Int.castRingHom (ZMod m)) (Int.gcd_dvd_left v.1 v.2))
    have hy : ((Int.gcd v.1 v.2):ZMod m) ∣ (v.2:ZMod m) := by
      simpa using (map_dvd (Int.castRingHom (ZMod m)) (Int.gcd_dvd_right v.1 v.2))
    exact (h.of_isCoprime_of_dvd_left hx).isUnit_of_dvd hy
  · intro h
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv'.mp h
    have he := congrArg (fun i : ℤ => (i:ZMod m)) (Int.gcd_eq_gcd_ab v.1 v.2)
    simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul] at he
    rw [he] at hu
    refine ⟨u*(Int.gcdA v.1 v.2:ZMod m),u*(Int.gcdB v.1 v.2:ZMod m),?_⟩
    convert hu using 1
    ring

theorem confined_of_dvd [NeZero m] {g : ℕ} (hd : g ∣ m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ m/g) : confined (g:ZMod m) := by
  intro u v hv h
  have hv' : m ∣ g*v.val := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,hv]
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hd (NeZero.pos m)
  have hdiv : m/g ∣ v.val := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [Nat.mul_div_cancel' hd]
    exact hv'
  have hp := (red_primitive m (repV (u,v))).mp (by rwa [red_repV])
  simp only [content,repV,mapV,Int.gcd_natCast_natCast] at hp
  rw [← ZMod.natCast_zmod_val u,ZMod.isUnit_iff_coprime]
  refine Nat.coprime_of_dvd fun p hprime hpu hpm => ?_
  exact Nat.not_coprime_of_dvd_of_dvd hprime.one_lt
    (Nat.dvd_gcd hpu ((hs p hprime hpm).trans hdiv)) hpm hp


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelShear -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- A single shear suffices over the whole composite modulus. We multiply
   the second column by the part of m away from the content of the first
   column, and add it to the first. This avoids a prime-by-prime choice. -/

namespace Columns

theorem dvd_content {a : ℕ} {z : Pair} :
    a ∣ content z ↔ (a:ℤ) ∣ z.1 ∧ (a:ℤ) ∣ z.2 := by
  rw [content,← Int.natCast_dvd_natCast]
  constructor
  · exact fun h => ⟨h.trans (Int.gcd_dvd_left ..),h.trans (Int.gcd_dvd_right ..)⟩
  · rintro ⟨h₁,h₂⟩
    rw [Int.gcd_eq_gcd_ab]
    exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)

theorem primitive_shear {m : ℕ} (hm : 0 < m) (C : M ℤ)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ content C.1 → p ∣ content C.2 → False) :
    ∃ t : ℤ, (content (shear C.1 C.2 t)).Coprime m := by
  let d := m.gcd (content C.1)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left ..) hm
  obtain ⟨v,hv,hf,t,he,ht⟩ := Part.exists_of_pos hd hm
  refine ⟨t,Nat.coprime_of_dvd fun p hp hps hpm => ?_⟩
  obtain ⟨hx,hy⟩ := dvd_content.mp hps
  have hpd : p ∣ d := by
    rcases hp.dvd_mul.mp (he ▸ hpm : p ∣ v*t) with h₁|h₂
    · exact (Nat.mem_primeFactors.mp (hf (hp.mem_primeFactors h₁ hv.ne'))).2.1
    · have ht' : (p:ℤ) ∣ (t:ℤ) := by exact_mod_cast h₂
      refine Nat.dvd_gcd hpm (dvd_content.mpr ⟨?_,?_⟩)
      · exact (dvd_add_left (dvd_mul_of_dvd_left ht' C.2.1)).mp hx
      · exact (dvd_add_left (dvd_mul_of_dvd_left ht' C.2.2)).mp hy
  have h₁ : p ∣ content C.1 := hpd.trans (Nat.gcd_dvd_right ..)
  obtain ⟨hx₁,hy₁⟩ := dvd_content.mp h₁
  have hcp : IsCoprime (p:ℤ) (t:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_natCast_natCast]
    exact ht.symm.of_dvd_left hpd
  refine h p hp hpm h₁ (dvd_content.mpr ⟨?_,?_⟩)
  · exact hcp.dvd_of_dvd_mul_left ((dvd_add_right hx₁).mp hx)
  · exact hcp.dvd_of_dvd_mul_left ((dvd_add_right hy₁).mp hy)

def depth (m : ℕ) (C : M ℤ) := m.gcd ((content C.1).gcd (content C.2))

theorem depth_dvd (m : ℕ) (C : M ℤ) : depth m C ∣ m := Nat.gcd_dvd_left ..

theorem depth_divides (m : ℕ) (C : M ℤ) :
    depth m C ∣ content C.1 ∧ depth m C ∣ content C.2 :=
  ⟨(Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..),
    (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)⟩

theorem content_mul (g : ℕ) {v : Pair} {p : ℕ} (hp : p ∣ content v) :
    g*p ∣ content (scale (g:ℤ) v) := by
  rw [dvd_content,Int.natCast_mul]
  obtain ⟨hx,hy⟩ := dvd_content.mp hp
  exact ⟨mul_dvd_mul (dvd_refl _) hx,mul_dvd_mul (dvd_refl _) hy⟩

theorem normalized {m : ℕ} (hm : 0 < m) (C : M ℤ)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ m / depth m C) :
    ∃ A : M ℤ, C = times (depth m C:ℤ) A ∧
      ∃ S : Shape (ZMod m), S.C = redM m A := by
  let g := depth m C
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (depth_dvd m C) hm
  obtain ⟨h₁,h₂⟩ := depth_divides m C
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := dvd_content.mp h₁
  obtain ⟨⟨z,hz⟩,⟨w,hw⟩⟩ := dvd_content.mp h₂
  let A : M ℤ := ((x,y),(z,w))
  have he : C = times (g:ℤ) A := Prod.ext (Prod.ext hx hy) (Prod.ext hz hw)
  refine ⟨A,he,?_⟩
  obtain ⟨t,ht⟩ := primitive_shear hm A (by
    intro p hp hpm ha hb
    have hmg : g*p ∣ m := by
      exact (mul_dvd_mul (dvd_refl g) (hs p hp hpm)).trans
        (dvd_of_eq (Nat.mul_div_cancel' (depth_dvd m C)))
    have hc₁ : g*p ∣ content C.1 := by rw [he]; exact content_mul g ha
    have hc₂ : g*p ∣ content C.2 := by rw [he]; exact content_mul g hb
    have hgp : g*p ∣ g := Nat.dvd_gcd hmg (Nat.dvd_gcd hc₁ hc₂)
    exact (lt_mul_of_one_lt_right hg hp.one_lt).not_ge (Nat.le_of_dvd hg hgp))
  have h := (red_primitive m _).mpr ht
  rw [red_shear] at h
  exact ⟨⟨redM m A,t,basisOf _ h,rfl⟩,rfl⟩


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelDetLift -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- The determinant condition on lifts modulo m², expressed in the
   coordinates modulo m. -/

namespace Columns

theorem red_divides {m g : ℕ} (hd : g ∣ m) (a : ℤ) :
    (g:ZMod m) ∣ (a:ZMod m) ↔ (g:ℤ) ∣ a := by
  constructor
  · rintro ⟨w,hw⟩
    have h := congrArg (ZMod.castHom hd (ZMod g)) hw
    rw [map_intCast,map_mul,map_natCast,ZMod.natCast_self,zero_mul] at h
    exact (red_zero g a).mp h
  · intro h
    simpa using (map_dvd (Int.castRingHom (ZMod m)) h)

def liftTest (m : ℕ) (C : M ℤ) (T : M (ZMod m)) :=
  (m:ℤ)^2 ∣ det C + (m:ℤ) * tangent C (repM T)

theorem liftTest_iff {m : ℕ} [NeZero m] {C : M ℤ} {a : ℤ} (ha : det C = (m:ℤ)*a)
    (T : M (ZMod m)) :
    liftTest m C T ↔ tangent (redM m C) T = -(a:ZMod m) := by
  have hm : (m:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have he : tangent (redM m C) T = ((tangent C (repM T):ℤ):ZMod m) := by
    rw [← red_tangent,red_repM]
  rw [liftTest,ha,← mul_add,sq,mul_dvd_mul_iff_left hm,← red_zero,
    Int.cast_add,← he,add_comm,eq_neg_iff_add_eq_zero]

theorem depth_det {m g : ℕ} (hg : 0 < g) {A C : M ℤ} (hC : C = times (g:ℤ) A)
    {a : ℤ} (ha : det C = (m:ℤ)*a) (hm : 0 < m) :
    (g:ℤ) ∣ a ↔ (g:ZMod m)*det (redM m A) = 0 := by
  have hg' : (g:ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hm' : (m:ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : (m:ℤ)*a = (g:ℤ)*((g:ℤ)*det A) := by
    rw [← ha,hC,det_times,sq,mul_assoc]
  have he' : (g:ZMod m)*det (redM m A) = (((g:ℤ)*det A:ℤ):ZMod m) := by
    rw [red_det,Int.cast_mul,Int.cast_natCast]
  rw [he',red_zero]
  rw [← mul_dvd_mul_iff_left hm',he,mul_comm (m:ℤ) (g:ℤ),mul_dvd_mul_iff_left hg']

theorem lift_count {m : ℕ} [NeZero m] (C : M ℤ)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ m / depth m C) :
    Nat.card (Present (redM m C)) * m^3 =
      Nat.card {T : M (ZMod m) // liftTest m C T} * Nat.card (UnitsIn (ZMod m)) := by
  let g := depth m C
  have hd : g ∣ m := depth_dvd _ _
  have hm := NeZero.pos m
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hd hm
  have hconf := confined_of_dvd hd hs
  obtain ⟨A,hA,S,hS⟩ := normalized hm C hs
  have hr : redM m C = times (g:ZMod m) S.C := by
    rw [hS]
    exact (congrArg (redM m) hA).trans (by rw [red_times,Int.cast_natCast])
  have hc : Nat.card (ZMod m) = m := by rw [Nat.card_eq_fintype_card,ZMod.card]
  by_cases h : (m:ℤ) ∣ det C
  · obtain ⟨a,ha⟩ := h
    have he : (g:ZMod m) ∣ -(a:ZMod m) ↔ (g:ZMod m)*det S.C = 0 := by
      rw [dvd_neg,red_divides hd,hS]
      exact depth_det hg hA ha hm
    have hf : {T : M (ZMod m) // liftTest m C T} ≃ LinearLift (redM m C) (-(a:ZMod m)) :=
      Equiv.subtypeEquivRight (liftTest_iff ha)
    rw [Nat.card_congr hf,hr]
    simpa only [hc] using S.count hconf he
  · have hz : (g:ZMod m)*det S.C ≠ 0 := by
      rw [hS,red_det,← Int.cast_natCast,← Int.cast_mul,Ne,red_zero]
      intro he
      apply h
      rw [hA,det_times,sq,mul_assoc]
      exact dvd_mul_of_dvd_right he _
    have hi : IsEmpty {T : M (ZMod m) // liftTest m C T} := by
      refine ⟨fun z => h ?_⟩
      have he := (dvd_pow_self (m:ℤ) (by decide : 2 ≠ 0)).trans z.property
      exact (dvd_add_left (dvd_mul_right _ _)).mp he
    rw [hr]
    have := S.noPresentation hconf hz
    simp


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelDigits -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Cartesian coordinates on a residue extension, with no coprimality
   requirement between the two layers. -/

namespace Columns

variable {m r : ℕ}

def digit (x : ZMod m × ZMod r) : ZMod (m*r) := (x.1.val:ZMod (m*r)) + m*x.2.val

def reduce (h : m ∣ r) : ZMod r →+* ZMod m := ZMod.castHom h (ZMod m)

theorem digit_reduce [NeZero m] (x : ZMod m × ZMod r) :
    reduce (dvd_mul_right m r) (digit x) = x.1 := by
  rw [digit,map_add,map_mul,map_natCast,map_natCast,map_natCast,
    ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val]

theorem digit_inj [NeZero m] [NeZero r] : Function.Injective (digit (m := m) (r := r)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have h : a = c := by
    have h' := congrArg (reduce (dvd_mul_right m r)) he
    rwa [digit_reduce,digit_reduce] at h'
  subst c
  simp only [digit] at he
  have he' := add_left_cancel he
  rw [← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff] at he'
  have hd := Nat.ModEq.mul_left_cancel' (NeZero.ne m) he'
  rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hd
  rw [hd]

def digits (m r : ℕ) [NeZero m] [NeZero r] : ZMod m × ZMod r ≃ ZMod (m*r) :=
  Equiv.ofBijective digit ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨digit_inj,by simp [Fintype.card_prod,ZMod.card]⟩)

def double {A B C : Type*} (e : A × B ≃ C) : V A × V B ≃ V C :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr e e)

def digitsV (m r : ℕ) [NeZero m] [NeZero r] :
    V (ZMod m) × V (ZMod r) ≃ V (ZMod (m*r)) := double (digits m r)

def digitsM (m r : ℕ) [NeZero m] [NeZero r] :
    M (ZMod m) × M (ZMod r) ≃ M (ZMod (m*r)) := double (digitsV m r)

def lowerV (h : m ∣ r) := mapV (reduce h)
def lowerM (h : m ∣ r) := mapM (reduce h)

@[simp] theorem lower_redV (h : m ∣ r) (v : Pair) : lowerV h (redV r v) = redV m v := by
  simp [lowerV,redV,mapV]

@[simp] theorem lower_redM (h : m ∣ r) (C : M ℤ) : lowerM h (redM r C) = redM m C := by
  simp [lowerM,redM,mapM,mapV]

theorem lowerV_trans {k : ℕ} (h : m ∣ r) (h' : r ∣ k) [NeZero k] (v : V (ZMod k)) :
    lowerV h (lowerV h' v) = lowerV (h.trans h') v := by
  rw [← red_repV v,lower_redV,lower_redV,lower_redV]

theorem lowerM_trans {k : ℕ} (h : m ∣ r) (h' : r ∣ k) [NeZero k] (v : M (ZMod k)) :
    lowerM h (lowerM h' v) = lowerM (h.trans h') v := by
  rw [← red_repM v,lower_redM,lower_redM,lower_redM]

def assemble (m : ℕ) (C T : M ℤ) : M ℤ :=
  (shear C.1 T.1 (m:ℤ),shear C.2 T.2 (m:ℤ))

theorem digitsV_eq [NeZero m] [NeZero r] (v : V (ZMod m)) (w : V (ZMod r)) :
    digitsV m r (v,w) = redV (m*r) (shear (repV v) (repV w) (m:ℤ)) := by
  change (digit (v.1,w.1),digit (v.2,w.2)) = _
  simp [digit,redV,repV,mapV,shear]

theorem digitsM_eq [NeZero m] [NeZero r] (C : M (ZMod m)) (T : M (ZMod r)) :
    digitsM m r (C,T) = redM (m*r) (assemble m (repM C) (repM T)) :=
  Prod.ext (digitsV_eq _ _) (digitsV_eq _ _)

@[simp] theorem digitsV_lower [NeZero m] [NeZero r] (v : V (ZMod m)) (w : V (ZMod r)) :
    lowerV (dvd_mul_right m r) (digitsV m r (v,w)) = v :=
  Prod.ext (digit_reduce (v.1,w.1)) (digit_reduce (v.2,w.2))

@[simp] theorem digitsM_lower [NeZero m] [NeZero r] (C : M (ZMod m)) (T : M (ZMod r)) :
    lowerM (dvd_mul_right m r) (digitsM m r (C,T)) = C :=
  Prod.ext (digitsV_lower _ _) (digitsV_lower _ _)

theorem det_expand (m : ℕ) (C T : M ℤ) :
    det (assemble m C T) = det C + (m:ℤ)*tangent C T + (m:ℤ)^2*det T := by
  simp only [assemble,shear,det,tangent,wedge]
  ring


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelCone -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Sum the pointwise rank-one count against an arbitrary test supported on
   matrices of admissible content. -/

namespace Columns

open Classical in
theorem sum_constant {A : Type*} [Fintype A] (P : A → Prop) (z : ℂ)
    [DecidablePred P] :
    (∑ a, if P a then z else 0) = (Nat.card {a // P a}:ℂ) * z := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_filter,sum_const,nsmul_eq_mul]

open Classical in
theorem push_sum {A B : Type*} [Fintype A] [Fintype B] (g : A → B)
    (P : A → Prop) [DecidablePred P] (f : B → ℂ) :
    (∑ a, if P a then f (g a) else 0) =
      ∑ b, (Nat.card {a // P a ∧ g a = b}:ℂ) * f b := by
  calc
    _ = ∑ a, ∑ b, if P a ∧ g a = b then f b else 0 := by
      apply sum_congr rfl
      intro a _
      by_cases h : P a <;> simp [h]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_constant _ _

variable {m : ℕ} [NeZero m]

open Classical in
def planeSum (f : M (ZMod m) → ℂ) := ∑ z : M (ZMod m), if primitive z.1 then f (outer z) else 0

open Classical in
def coneSum (f : M (ZMod m) → ℂ) := ∑ B : M (ZMod (m*m)),
  if det B = 0 then f (lowerM (dvd_mul_right m m) B) else 0

theorem planeSum_eq (f : M (ZMod m) → ℂ) :
    planeSum f = ∑ C, (Nat.card (Present C):ℂ) * f C := by
  classical
  exact push_sum outer (fun z => primitive z.1) f

theorem digit_lift (C T : M (ZMod m)) :
    det (digitsM m m (C,T)) = 0 ↔ liftTest m (repM C) T := by
  rw [digitsM_eq,red_det,red_zero,det_expand,Int.natCast_mul,← sq]
  exact dvd_add_left (dvd_mul_right _ _)

theorem coneSum_eq (f : M (ZMod m) → ℂ) :
    coneSum f = ∑ C, (Nat.card {T : M (ZMod m) // liftTest m (repM C) T}:ℂ) * f C := by
  classical
  unfold coneSum
  rw [← Equiv.sum_comp (digitsM m m),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro C _
  simp only [digitsM_lower,digit_lift]
  exact sum_constant _ _

def good (m : ℕ) (C : M (ZMod m)) :=
  ∀ p : ℕ, p.Prime → p ∣ m → p ∣ m / depth m (repM C)

theorem change_det (f : M (ZMod m) → ℂ) (hf : ∀ C, f C ≠ 0 → good m C) :
    (m:ℂ)^3 * planeSum f = (Nat.card (UnitsIn (ZMod m)):ℂ) * coneSum f := by
  rw [planeSum_eq,coneSum_eq,mul_sum,mul_sum]
  apply sum_congr rfl
  intro C _
  by_cases h : f C = 0
  · simp [h]
  have he := lift_count (repM C) (hf C h)
  rw [red_repM] at he
  rw [← mul_assoc,← mul_assoc,mul_comm ((m:ℂ)^3),mul_comm (Nat.card (UnitsIn (ZMod m)):ℂ)]
  exact congrArg (fun z : ℂ => z * f C) (by exact_mod_cast he)

theorem equality_of_cones (f g : M (ZMod m) → ℂ)
    (hf : ∀ C, f C ≠ 0 → good m C) (hg : ∀ C, g C ≠ 0 → good m C)
    (h : coneSum f = coneSum g) : planeSum f = planeSum g := by
  apply mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero (R := ℂ) |>.mpr (NeZero.ne m)))
  rw [change_det f hf,change_det g hg,h]


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelParity -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- The image of the change of coordinates C ↦ (Z,W) is exactly the
   parity constraint. All nonempty fibers have equal cardinality. -/

namespace Columns

variable {R : Type*} [CommRing R]

def points (C : M R) : M R :=
  ((C.1.1+C.2.2,C.2.1-C.1.2),(C.1.1-C.2.2,C.2.1+C.1.2))

def norm (z : V R) := z.1^2 + z.2^2

def parity (X : M R) := (2:R) ∣ X.1.1-X.2.1 ∧ (2:R) ∣ X.2.2-X.1.2

theorem points_sub (C D : M R) : points (C-D) = points C - points D := by
  ext <;> simp [points] <;> ring

theorem points_add (C D : M R) : points (C+D) = points C + points D := by
  ext <;> simp [points] <;> ring

theorem points_zero : points (0 : M R) = 0 := by
  ext <;> simp [points]

theorem norm_det (C : M R) :
    norm (points C).1 - norm (points C).2 = 4*det C := by
  simp only [points,norm,det,wedge]
  ring

theorem points_image (X : M R) : (∃ C, points C = X) ↔ parity X := by
  constructor
  · rintro ⟨C,rfl⟩
    exact ⟨⟨C.2.2,by simp only [points]; ring⟩,⟨C.1.2,by simp only [points]; ring⟩⟩
  · rintro ⟨⟨s,hs⟩,⟨q,hq⟩⟩
    refine ⟨((X.1.1-s,q),(X.1.2+q,s)),?_⟩
    ext <;> simp [points]
    · linear_combination hs
    · linear_combination -hq

def translate (C : M R) :
    {D : M R // points D = points C} ≃ {D : M R // points D = 0} :=
  Equiv.subtypeEquiv (Equiv.subRight C) (by
    intro D
    change _ ↔ points (D-C) = 0
    rw [points_sub,sub_eq_zero])

def kernelSize (R : Type*) [CommRing R] := Nat.card {D : M R // points D = 0}

theorem kernel_pos (R : Type*) [CommRing R] [Finite R] : 0 < kernelSize R := by
  have h : Nonempty {D : M R // points D = 0} := ⟨⟨0,points_zero⟩⟩
  exact Nat.card_pos

theorem count_points [Finite R] (X : M R) [Decidable (parity X)] :
    Nat.card {D : M R // points D = X} = if parity X then kernelSize R else 0 := by
  split
  · next h =>
      obtain ⟨C,rfl⟩ := (points_image X).mpr h
      exact Nat.card_congr (translate C)
  · next h =>
      have hi : IsEmpty {D : M R // points D = X} :=
        ⟨fun z => h ((points_image X).mp ⟨z.val,z.property⟩)⟩
      simp

open Classical in
theorem sum_points [Fintype R] (F : M R → ℂ) :
    ∑ C, F (points C) = (kernelSize R:ℂ) * ∑ X, if parity X then F X else 0 := by
  have hp := push_sum points (fun _ => True) F
  simp only [ite_true,true_and] at hp
  rw [hp,mul_sum]
  apply sum_congr rfl
  intro X _
  rw [count_points]
  split <;> simp

variable {m r : ℕ}

@[simp] theorem red_points (m : ℕ) (C : M ℤ) : points (redM m C) = redM m (points C) := by
  simp [points,redM,mapM,mapV]

@[simp] theorem lower_points (h : m ∣ r) (C : M (ZMod r)) :
    points (lowerM h C) = lowerM h (points C) := by
  simp [points,lowerM,mapM,mapV]

@[simp] theorem red_norm (m : ℕ) (z : Pair) :
    norm (redV m z) = (modulus z:ZMod m) := by
  rw [← Int.cast_natCast,modulus_int]
  simp [norm,redV,mapV]

theorem parity_lower [NeZero m] (h : 2 ∣ m) (X : M (ZMod m)) :
    parity X ↔ lowerV h X.1 = lowerV h X.2 := by
  rw [← red_repM X]
  generalize repM X = C
  have he (x y : ℤ) : (2:ZMod m) ∣ (x:ZMod m) - y ↔ (x:ZMod 2) = y := by
    rw [← Int.cast_sub,← Nat.cast_ofNat,red_divides h,← red_zero,Int.cast_sub,sub_eq_zero]
  change ((2:ZMod m) ∣ (C.1.1:ZMod m)-C.2.1 ∧ (2:ZMod m) ∣ (C.2.2:ZMod m)-C.1.2) ↔
    lowerV h (redV m C.1) = lowerV h (redV m C.2)
  rw [lower_redV,lower_redV,he,he,Prod.ext_iff]
  exact and_congr Iff.rfl eq_comm

theorem norm_lower [NeZero m] (C : M (ZMod (m*4))) :
    norm (points C).1 = norm (points C).2 ↔ det (lowerM (dvd_mul_right m 4) C) = 0 := by
  rw [← sub_eq_zero,norm_det,← red_repM C]
  generalize repM C = D
  rw [lower_redM,red_det,red_det,← Int.cast_ofNat,← Int.cast_mul,red_zero,
    Int.natCast_mul,Nat.cast_ofNat,mul_comm (m:ℤ),mul_dvd_mul_iff_left (by norm_num : (4:ℤ) ≠ 0),
    red_zero]


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelFiber -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- The two components become independent uniforms on the same norm and
   parity fiber once the high modulus is introduced. -/

namespace Columns

variable {m : ℕ} [NeZero m]

abbrev large (m : ℕ) := m*m*4
abbrev Points (m : ℕ) := V (ZMod m)
abbrev Values (m : ℕ) := M (ZMod m)

theorem lower_large (m : ℕ) : m ∣ large m := (dvd_mul_right m m).trans (dvd_mul_right _ 4)
theorem even_large (m : ℕ) : 2 ∣ large m := dvd_mul_of_dvd_right (by decide) _

def classOf {m : ℕ} (h : 2 ∣ m) (x : Points m) := (norm x,lowerV h x)

def localSum (F : Values m → ℂ) :=
  ∑ X : Values (large m),
    if classOf (even_large m) X.1 = classOf (even_large m) X.2 then
      F (lowerM (lower_large m) X)
    else 0

theorem raise_sum (F : Values m → ℂ) :
    ∑ X : Values (m*4), F (lowerM (dvd_mul_right m 4) X) =
      (4:ℂ)^4 * ∑ Y, F Y := by
  rw [← Equiv.sum_comp (digitsM m 4),Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [digitsM_lower,sum_const,card_univ,nsmul_eq_mul,M,V,Fintype.card_prod,
    ZMod.card]
  push_cast
  ring

theorem cone_local (F : Values m → ℂ) :
    (4:ℂ)^4 * coneSum (fun C => F (points C)) =
      (kernelSize (ZMod (large m)):ℂ) * localSum F := by
  classical
  unfold coneSum
  rw [← raise_sum]
  let G (X : Values (large m)) :=
    if norm X.1 = norm X.2 then F (lowerM (lower_large m) X) else 0
  calc
    _ = ∑ C, G (points C) := by
      refine sum_congr rfl fun C _ => ?_
      simp only [G,norm_lower,lower_points,lowerM_trans]
    _ = _ := by
      rw [sum_points,localSum]
      congr 1
      refine sum_congr rfl fun X _ => ?_
      have he : classOf (even_large m) X.1 = classOf (even_large m) X.2 ↔
          norm X.1 = norm X.2 ∧ lowerV (even_large m) X.1 = lowerV (even_large m) X.2 :=
        Prod.ext_iff
      by_cases hp : lowerV (even_large m) X.1 = lowerV (even_large m) X.2 <;>
        simp only [parity_lower (even_large m),he,G,hp,and_true,and_false,ite_true,ite_false]

theorem sum_by_fibers (F G : Values m → ℂ)
    (hf : ∀ C, F (points C) ≠ 0 → good m C)
    (hg : ∀ C, G (points C) ≠ 0 → good m C) (h : localSum F = localSum G) :
    planeSum (fun C => F (points C)) = planeSum (fun C => G (points C)) := by
  apply equality_of_cones _ _ hf hg
  apply mul_left_cancel₀ (by norm_num : (4:ℂ)^4 ≠ 0)
  rw [cone_local,cone_local,h]


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelMean -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Elementary conditional expectation on finite fibers. -/

namespace Columns

variable {A B : Type*} [Fintype A] [DecidableEq B]

def fiber (K : A → B) (x : A) := univ.filter fun y => K y = K x

def mean (K : A → B) (F : A → ℂ) (x : A) :=
  (∑ y ∈ fiber K x, F y) / ((fiber K x).card:ℂ)

theorem fiber_nonempty (K : A → B) (x : A) : (fiber K x).Nonempty :=
  ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem fiber_eq {K : A → B} {x y : A} (h : K x = K y) : fiber K x = fiber K y := by
  simp only [fiber,h]

theorem mean_eq (F : A → ℂ) {K : A → B} {x y : A} (h : K x = K y) :
    mean K F x = mean K F y := by
  simp only [mean,fiber_eq h]

theorem mean_card (K : A → B) (F : A → ℂ) (x : A) :
    mean K F x * ((fiber K x).card:ℂ) = ∑ y ∈ fiber K x, F y :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (fiber_nonempty _ _).card_pos.ne')

theorem mean_bound (K : A → B) {F : A → ℂ} (h : ∀ x, ‖F x‖ ≤ 1) (x : A) :
    ‖mean K F x‖ ≤ 1 := by
  rw [mean,norm_div,Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (by positivity)
  exact (norm_sum_le _ _).trans ((sum_le_sum fun y _ => h y).trans_eq (by simp))

theorem mean_const (K : A → B) (c : ℂ) (x : A) : mean K (fun _ => c) x = c := by
  rw [mean,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (fiber_nonempty _ _).card_pos.ne')

theorem mean_conj (K : A → B) (F : A → ℂ) (x : A) :
    mean K (fun y => conj (F y)) x = conj (mean K F x) := by
  simp [mean]

theorem replace_mean (K : A → B) (F G : A → ℂ) (h : ∀ x y, K x = K y → G x = G y) :
    ∑ x, G x * mean K F x = ∑ x, G x * F x := by
  calc
    _ = ∑ x, ∑ y, if K y = K x then G y * F y / ((fiber K y).card:ℂ) else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [mean,← sum_filter,← mul_div_assoc,mul_sum,sum_div]
      refine sum_congr rfl fun y hy => ?_
      have he := (mem_filter.mp hy).2
      rw [fiber_eq he,h _ _ he]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      have he : (univ.filter fun x => K y = K x) = fiber K y := by
        ext x
        simp [fiber,eq_comm]
      rw [← sum_filter,he,sum_const,nsmul_eq_mul]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (fiber_nonempty _ _).card_pos.ne')

def cross (K : A → B) (H F G : A → ℂ) :=
  ∑ x, ∑ y, if K x = K y then H x * (F x * conj (G y)) else 0

def diagonal (K : A → B) (H F G : A → ℂ) :=
  ∑ x, ∑ y, if K x = K y then H x * (F x * conj (G x)) else 0

theorem conditional (K : A → B) (H F G : A → ℂ)
    (h : ∀ x y, K x = K y → H x = H y) :
    cross K H F G = diagonal K H (mean K F) (mean K G) := by
  let J (x : A) := H x * conj (mean K G x) * ((fiber K x).card:ℂ)
  have hJ (x y : A) (he : K x = K y) : J x = J y := by
    unfold J
    rw [h _ _ he,mean_eq G he,fiber_eq he]
  have he (x : A) : (univ.filter fun y => K x = K y) = fiber K x := by
    ext y
    simp [fiber,eq_comm]
  calc
    _ = ∑ x, J x * F x := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter,he,← mul_sum,← mul_sum,← map_sum,← mean_card K G x]
      unfold J
      rw [map_mul,map_natCast]
      ring
    _ = ∑ x, J x * mean K F x := (replace_mean _ _ _ hJ).symm
    _ = _ := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter,he,sum_const,nsmul_eq_mul]
      unfold J
      ring


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelOrbit -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Explicit finite norm-and-parity projection, using integer representatives
   so that the value can later be compared at different precisions. -/

namespace Columns

variable {m d : ℕ}

def same (m : ℕ) (z w : Pair) :=
  modulus w ≡ modulus z [MOD m] ∧ redV 2 w = redV 2 z

open Classical in
def total (m : ℕ) [NeZero m] (F : Pair → ℂ) (z : Pair) :=
  ∑ w : Points m, if same m z (repV w) then F (repV w) else 0

def projectAt (m : ℕ) [NeZero m] (F : Pair → ℂ) (z : Pair) :=
  total m F z / total m (fun _ => 1) z

theorem same_iff (he : 2 ∣ m) (z w : Pair) :
    same m z w ↔ classOf he (redV m w) = classOf he (redV m z) := by
  simp only [same,classOf,Prod.mk.injEq,red_norm,lower_redV,ZMod.natCast_eq_natCast_iff]

theorem total_eq [NeZero m] (he : 2 ∣ m) (z : Pair) (F : Pair → ℂ) :
    total m F z = ∑ w ∈ fiber (classOf he) (redV m z), F (repV w) := by
  classical
  simp only [total,fiber,sum_filter,same_iff he,red_repV]

theorem projectAt_eq [NeZero m] (he : 2 ∣ m) (z : Pair) (F : Pair → ℂ) :
    projectAt m F z = mean (classOf he) (F ∘ repV) (redV m z) := by
  simp only [projectAt,total_eq he,sum_const,nsmul_eq_mul,mul_one,mean,Function.comp_apply]

theorem period_red {F : Pair → ℂ} (hp : period d F) {z w : Pair} (h : redV d z = redV d w) :
    F z = F w := by
  exact hp _ _ _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst h))
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd h))

theorem period_mono {F : Pair → ℂ} (hp : period d F) (h : d ∣ m) : period m F := by
  intro x x' y y' hx hy
  have hd : (d:ℤ) ∣ (m:ℤ) := by exact_mod_cast h
  exact hp _ _ _ _ (hx.of_dvd hd) (hy.of_dvd hd)

theorem rep_period [NeZero m] {F : Pair → ℂ} (hp : period d F)
    (h : d ∣ m) (z : Pair) : F (repV (redV m z)) = F z := by
  exact period_red (period_mono hp h) (red_repV _)

theorem lower_period [NeZero m] [NeZero d] {F : Pair → ℂ} (hp : period d F)
    (h : d ∣ m) (z : Points m) : F (repV (lowerV h z)) = F (repV z) := by
  exact period_red hp (by rw [red_repV,← lower_redV h (repV z),red_repV])

def denominator (r : Residue) := 2*r.d

theorem denominator_gt (r : Residue) : 1 < denominator r := by
  have := r.pos
  unfold denominator
  omega

theorem denominator_pos (r : Residue) : 0 < denominator r := Nat.zero_lt_of_lt (denominator_gt r)

def entire (d n : ℕ) := if h : 0 < d ∧ 0 < n then (Part.exists_of_pos h.1 h.2).choose else 1

theorem entire_pos (d n : ℕ) : 0 < entire d n := by
  unfold entire
  split
  · next h => exact (Part.exists_of_pos h.1 h.2).choose_spec.1
  · decide

theorem entire_part {n : ℕ} (hd : 0 < d) (hn : 0 < n) : Part d n (entire d n) := by
  rw [entire,dite_eq_left ⟨hd,hn⟩]
  exact (Part.exists_of_pos hd hn).choose_spec

def atomPrecision (r : Residue) (z : Pair) :=
  denominator r * entire (denominator r) (modulus z)

instance atomPrecision_ne (r : Residue) (z : Pair) : NeZero (atomPrecision r z) :=
  ⟨(Nat.mul_pos (denominator_pos r) (entire_pos _ (modulus z))).ne'⟩

def residueValue (r : Residue) (z : Pair) :=
  if modulus z = 0 then r.eval z
  else projectAt (large (atomPrecision r z)) r.eval z

def assignment : FiniteProjection where
  P := residueValue
  one := by
    intro z
    rw [residueValue]
    split
    · exact Residue.eval_zero z
    · rw [projectAt_eq (even_large _)]
      simpa only [Function.comp_def,Residue.eval_zero] using
        mean_const (classOf (even_large (atomPrecision Residue.zero z))) 1
          (redV (large (atomPrecision Residue.zero z)) z)
  neg := by
    intro r z
    rw [residueValue,residueValue]
    split
    · exact Residue.eval_neg r _
    · rw [projectAt_eq (even_large _),projectAt_eq (even_large _)]
      simp only [Function.comp_def,Residue.eval_neg,mean_conj]
      rfl
  bound := by
    intro r z
    rw [residueValue]
    split
    · exact (Residue.eval_norm r z).le
    · rw [projectAt_eq (even_large _)]
      exact mean_bound _ (fun _ => (Residue.eval_norm _ _).le) _


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelScalar -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- A scalar congruent to one modulo the atom denominator transports an
   entire norm fiber. The required quadratic map is a permutation without
   any prime-by-prime calculation. -/

namespace Columns

def supported (d m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → p ∣ d

namespace supported

variable {d m r : ℕ}

theorem reflexive (d : ℕ) : supported d d := fun _ _ h => h

theorem of_dvd (h : m ∣ d) : supported d m := fun _ _ h' => h'.trans h

theorem mul (h : supported d m) (h' : supported d r) : supported d (m*r) := by
  intro p hp hpm
  exact (hp.dvd_mul.mp hpm).elim (h p hp) (h' p hp)

theorem large' (h : supported d m) (hd : 2 ∣ d) : supported d (large m) := by
  have h₂ := of_dvd hd
  exact (h.mul h).mul (show supported d 4 from h₂.mul h₂)

theorem part {n u : ℕ} (h : Part d n u) : supported d u :=
  fun _ hp hu => (Nat.mem_primeFactors.mp
    (h.2.1 (hp.mem_primeFactors hu h.1.ne'))).2.1

theorem coprime (h : supported d m) {c : ℕ} (hc : c.Coprime d) : c.Coprime m := by
  refine Nat.coprime_of_dvd fun p hp hpc hpm => ?_
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpc (h p hp hpm) hc

theorem unit_one_add [NeZero m] (h : supported d m) (v : ZMod m) :
    IsUnit (1 + (d:ZMod m)*v) := by
  have he : 1 + (d:ZMod m)*v = ((1+d*v.val:ℕ):ZMod m) := by
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_one]
  rw [he,ZMod.isUnit_iff_coprime]
  exact h.coprime (by simp)

theorem perm [NeZero m] (h : supported d m) {c : ℕ} (hc : c.Coprime d) (y : ZMod m) :
    ∃ t : ZMod m, (c:ZMod m)*(t + d*t^2) = y := by
  let f := fun t : ZMod m => (c:ZMod m)*(t + d*t^2)
  have hu : IsUnit (c:ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr (h.coprime hc)
  have hi : Function.Injective f := by
    intro t u he
    have hx := hu.mul_left_cancel he
    apply (h.unit_one_add (t+u)).mul_right_cancel
    linear_combination hx
  exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩).surjective y

theorem transport [NeZero m] (h : supported d m) {n u k : ℕ}
    (hn : Part d n u) (hk : n ≡ k [MOD 4*d*u]) :
    ∃ a : ℕ, a.Coprime m ∧ a ≡ 1 [MOD d] ∧ a^2*n ≡ k [MOD m] := by
  obtain ⟨c,he,hc⟩ := hn.2.2
  obtain ⟨δ,hδ⟩ := Nat.modEq_iff_dvd.mp hk
  obtain ⟨t,ht⟩ := h.perm hc (δ:ZMod m)
  refine ⟨1+d*(2*t.val),h.coprime (by simp),?_,?_⟩
  · exact Nat.ModEq.refl 1 |>.add (Dvd.dvd.modEq_zero_nat (dvd_mul_right d (2*t.val)))
      |>.trans (by rw [Nat.add_zero])
  · have hh := congrArg (fun i : ℤ => (i:ZMod m)) hδ
    push_cast at hh
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val,sub_eq_iff_eq_add.mp hh,he,Nat.cast_mul]
    linear_combination 4*(d:ZMod m)*u*ht

end supported


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelTransport -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Transport by a scalar unit. This directly proves that the projected
   residue test is independent of all unused precision. -/

namespace Columns

variable {d m r u : ℕ}

theorem norm_scale {R : Type*} [CommRing R] (a : R) (v : V R) :
    norm (scale a v) = a^2 * norm v := by
  simp only [norm,scale]
  ring

theorem scale_bij {R : Type*} [CommRing R] [Fintype R] {a : R} (ha : IsUnit a) :
    Function.Bijective (scale a) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y h
  exact Prod.ext (ha.mul_left_cancel (congrArg Prod.fst h))
    (ha.mul_left_cancel (congrArg Prod.snd h))

theorem lower_scale {a : ℕ} (hd : d ∣ m) (ha : a ≡ 1 [MOD d]) (x : Points m) :
    lowerV hd (scale (a:ZMod m) x) = lowerV hd x := by
  have h : (a:ZMod d) = 1 := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha
  simp [lowerV,mapV,scale,h]

theorem total_transport [NeZero m] (hd : d ∣ m) (he : 2 ∣ d) (hs : supported d m)
    {z w : Pair} (hz : Part d (modulus z) u) (hn : modulus z ≡ modulus w [MOD 4*d*u])
    (hp : redV 2 z = redV 2 w) {F : Pair → ℂ} (hf : period d F) :
    total m F z = total m F w := by
  classical
  obtain ⟨a,ha,ha',h⟩ := hs.transport hz hn
  have hu := (ZMod.isUnit_iff_coprime a m).mpr ha
  have hh : (a:ZMod m)^2 * (modulus z:ZMod m) = (modulus w:ZMod m) := by
    rw [← ZMod.natCast_eq_natCast_iff] at h
    push_cast at h
    exact h
  let e : Points m ≃ Points m := Equiv.ofBijective _ (scale_bij hu)
  unfold total
  apply Fintype.sum_equiv e
  intro x
  have hr : redV d (repV (e x)) = redV d (repV x) := by
    rw [← lower_redV hd,← lower_redV hd (repV x),red_repV,red_repV]
    exact lower_scale hd ha' x
  have h₂ := he.trans hd
  have hlow : lowerV h₂ (e x) = lowerV h₂ x := lower_scale h₂ (ha'.of_dvd he) x
  have hiff : same m z (repV x) ↔ same m w (repV (e x)) := by
    rw [same_iff h₂,same_iff h₂,red_repV,red_repV,classOf,classOf,classOf,classOf,
      red_norm,red_norm,lower_redV,lower_redV,hp,hlow,← hh]
    have hscale : norm (e x) = (a:ZMod m)^2 * norm x := norm_scale _ _
    rw [hscale]
    constructor
    · intro heq
      have heq₂ := congrArg Prod.snd heq
      exact Prod.ext (congrArg (fun w => (a:ZMod m)^2*w) (congrArg Prod.fst heq))
        heq₂
    · intro heq
      have heq₂ := congrArg Prod.snd heq
      exact Prod.ext ((hu.pow 2).mul_left_cancel (congrArg Prod.fst heq)) heq₂
  simp only [hiff,period_red hf hr]

theorem project_transport [NeZero m] (hd : d ∣ m) (he : 2 ∣ d) (hs : supported d m)
    {z w : Pair} (hz : Part d (modulus z) u) (hn : modulus z ≡ modulus w [MOD 4*d*u])
    (hp : redV 2 z = redV 2 w) {F : Pair → ℂ} (hf : period d F) :
    projectAt m F z = projectAt m F w := by
  rw [projectAt,projectAt,total_transport hd he hs hz hn hp hf,
    total_transport hd he hs hz hn hp (F := fun _ => 1) (by intro; intros; rfl)]

theorem norm_equiv {z w : Pair} (h : redV d z = redV d w) :
    modulus z ≡ modulus w [MOD d] := by
  rw [← ZMod.natCast_eq_natCast_iff,← red_norm,← red_norm,h]

theorem redV_of_dvd {z w : Pair} (h : redV m z = redV m w) (hd : d ∣ m) :
    redV d z = redV d w := by
  rw [← lower_redV hd,h,lower_redV]

theorem atom_even (r : Residue) : 2 ∣ denominator r := dvd_mul_right _ _

theorem assignment_precise : Precise assignment := by
  intro r d u hrd z w hz hx hy
  have he : denominator r ∣ d := hrd
  by_cases hdz : d = 0
  · subst d
    simp only [prec,mul_zero,zero_mul,Nat.cast_zero,Int.ModEq,Int.emod_zero] at hx hy
    rw [Prod.ext hx hy]
  have hd : 1 < d := (denominator_gt r).trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hdz) he)
  have hzw : redV (prec d u) z = redV (prec d u) w :=
    Prod.ext ((ZMod.intCast_eq_intCast_iff _ _ _).mpr hx)
      ((ZMod.intCast_eq_intCast_iff _ _ _).mpr hy)
  have h₀ : 0 < modulus z := hz.pos hd
  let a := entire (denominator r) (modulus z)
  have ha := entire_part (denominator_pos r) h₀
  have hau : a ∣ u := Part.supported (by omega : 0 < d) ha he hz
  have hm : 4*denominator r*a ∣ prec d u := by
    exact mul_dvd_mul (mul_dvd_mul (dvd_refl 4) he)
      (hau.trans (dvd_pow_self u (by decide)))
  have h₁ := norm_equiv (redV_of_dvd hzw hm)
  have hb := ha.modEq (h₁.of_dvd (by rw [mul_assoc]; exact dvd_mul_left _ _))
  have h₂ : 0 < modulus w := hb.pos (denominator_gt r)
  have hatom : atomPrecision r w = atomPrecision r z := by
    unfold atomPrecision
    rw [(entire_part (denominator_pos r) h₂).unique hb]
  have hpar : redV 2 z = redV 2 w := redV_of_dvd hzw
    (((atom_even r).trans he).trans ((dvd_mul_right d u).trans (prec_dvd d u)))
  change residueValue r z = residueValue r w
  rw [residueValue,residueValue,ite_eq_right h₀.ne',ite_eq_right h₂.ne']
  simp only [hatom]
  have hsup : supported (denominator r) (atomPrecision r z) :=
    (supported.reflexive _).mul (supported.part ha)
  exact project_transport (m := large (atomPrecision r z))
    ((dvd_mul_right (denominator r) a).trans (lower_large (atomPrecision r z))) (atom_even r)
    (hsup.large' (atom_even r)) ha h₁ hpar (period_mono r.periodic (dvd_mul_left _ _))


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelRefine -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Enlarging the modulus at existing primes is harmless. Average the
   refined fibers over one coarse fiber and transport via a scalar unit. -/

namespace Columns

variable {m d u k : ℕ}

theorem same_mono {z w : Pair} (h : same k z w) (hd : m ∣ k) : same m z w :=
  ⟨h.1.of_dvd hd,h.2⟩

theorem same_iff_of_same {x y z : Pair} (h : same d x y) :
    same d z x ↔ same d z y :=
  ⟨fun h' => ⟨h.1.trans h'.1,h.2.trans h'.2⟩,
   fun h' => ⟨h.1.symm.trans h'.1,h.2.symm.trans h'.2⟩⟩

open Classical in
def flag (d : ℕ) (z : Pair) (x : Points k) : ℂ := if same d z (repV x) then 1 else 0

open Classical in
theorem flag_eq [NeZero k] (he : 2 ∣ k) (hk : m ∣ k) (z : Pair)
    (x y : Points k) (h : classOf he x = classOf he y) : flag m z x = flag m z y := by
  have h' : same k (repV y) (repV x) := by
    rw [same_iff he,red_repV,red_repV,h]
  simp only [flag,same_iff_of_same (same_mono h' hk)]

theorem flag_lift [NeZero m] [NeZero k] (he : 2 ∣ m) {F : Pair → ℂ} (hf : period m F)
    (z : Pair) :
    (∑ x : Points (m*k), flag m z x * F (repV x)) = (k:ℂ)^2 * total m F z := by
  classical
  rw [← Equiv.sum_comp (digitsV m k),Fintype.sum_prod_type,total,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have eq (w : Points k) :
      flag m z (digitsV m k (y,w)) * F (repV (digitsV m k (y,w))) =
        if same m z (repV y) then F (repV y) else 0 := by
    have h : redV m (repV (digitsV m k (y,w))) = redV m (repV y) := by
      rw [← lower_redV (dvd_mul_right m k),red_repV,digitsV_lower,red_repV]
    simp only [flag,same_iff he,h,period_red hf h,ite_mul,one_mul,zero_mul]
  simp only [eq,sum_const,card_univ,nsmul_eq_mul,V,Fintype.card_prod,ZMod.card]
  push_cast
  rw [sq]

theorem total_ne_zero [NeZero m] (he : 2 ∣ m) (z : Pair) :
    total m (fun _ => 1) z ≠ 0 := by
  rw [total_eq he,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_ne_zero.mpr (fiber_nonempty _ _).card_pos.ne'

theorem flag_mean [NeZero k] (he : 2 ∣ d) (hd : 4*d*u ∣ m) (hk : m ∣ k)
    (hs : supported d k) {z : Pair} (hz : Part d (modulus z) u)
    {F : Pair → ℂ} (hf : period d F) :
    (∑ x : Points k, flag m z x * F (repV x)) =
      (∑ x : Points k, flag m z x) * projectAt k F z := by
  classical
  have hdm : d ∣ m := ((dvd_mul_left d 4).trans (dvd_mul_right _ u)).trans hd
  have he' := he.trans (hdm.trans hk)
  rw [sum_mul]
  change (∑ x : Points k, flag m z x * (F ∘ repV) x) = _
  rw [← replace_mean (classOf he') _ _ (flag_eq he' hk z)]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : same m z (repV x)
  · have ht := project_transport (hdm.trans hk) he hs hz (hx.1.symm.of_dvd hd) hx.2.symm hf
    rw [ht,projectAt_eq he',red_repV]
  · simp [flag,hx]

theorem refine_supported [NeZero m] [NeZero k] (he : 2 ∣ d) (hd : 4*d*u ∣ m) (hk : m ∣ k)
    (hs : supported d k) {z : Pair} (hz : Part d (modulus z) u)
    {F : Pair → ℂ} (hf : period d F) : projectAt m F z = projectAt k F z := by
  have hdm : d ∣ m := ((dvd_mul_left d 4).trans (dvd_mul_right _ u)).trans hd
  have hm := he.trans hdm
  obtain ⟨r,hr⟩ := hk
  have hr' : 0 < r := Nat.pos_of_dvd_of_pos ⟨m,hr.trans (mul_comm _ _)⟩ (NeZero.pos k)
  have hne : NeZero r := ⟨hr'.ne'⟩
  subst k
  have h₁ := flag_mean he hd (dvd_mul_right m r) hs hz hf
  have h₂ := flag_lift (k := r) hm (F := fun _ => 1) (by intro; intros; rfl) z
  simp only [mul_one] at h₂
  rw [flag_lift hm (period_mono hf hdm),h₂,mul_assoc] at h₁
  rw [projectAt,div_eq_iff (total_ne_zero hm z),mul_comm (projectAt _ _ _)]
  exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hr'.ne')) h₁


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelCRT -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Independent coprime residue factors, with explicit reduction maps. -/

namespace Columns

variable {m r : ℕ} [NeZero m] [NeZero r]

def splitResidue (hc : m.Coprime r) : ZMod (m*r) ≃ ZMod m × ZMod r := by
  let f (x : ZMod (m*r)) := (reduce (dvd_mul_right m r) x,reduce (dvd_mul_left r m) x)
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  refine ⟨?_,by simp [ZMod.card]⟩
  intro x y h
  rw [← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,ZMod.natCast_eq_natCast_iff,
    ← Nat.modEq_and_modEq_iff_modEq_mul hc]
  constructor
  · have h' := congrArg Prod.fst h
    change reduce _ x = reduce _ y at h'
    rwa [← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,map_natCast,map_natCast,
      ZMod.natCast_eq_natCast_iff] at h'
  · have h' := congrArg Prod.snd h
    change reduce _ x = reduce _ y at h'
    rwa [← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,map_natCast,map_natCast,
      ZMod.natCast_eq_natCast_iff] at h'

def combineV (hc : m.Coprime r) : Points m × Points r ≃ Points (m*r) :=
  double (splitResidue hc).symm

def combineM (hc : m.Coprime r) : Values m × Values r ≃ Values (m*r) :=
  double (combineV hc)

@[simp] theorem combineV_left (hc : m.Coprime r) (x : Points m) (y : Points r) :
    lowerV (dvd_mul_right m r) (combineV hc (x,y)) = x :=
  by
    have h₁ := congrArg Prod.fst ((splitResidue hc).apply_symm_apply (x.1,y.1))
    have h₂ := congrArg Prod.fst ((splitResidue hc).apply_symm_apply (x.2,y.2))
    exact Prod.ext h₁ h₂

@[simp] theorem combineV_right (hc : m.Coprime r) (x : Points m) (y : Points r) :
    lowerV (dvd_mul_left r m) (combineV hc (x,y)) = y :=
  by
    have h₁ := congrArg Prod.snd ((splitResidue hc).apply_symm_apply (x.1,y.1))
    have h₂ := congrArg Prod.snd ((splitResidue hc).apply_symm_apply (x.2,y.2))
    exact Prod.ext h₁ h₂

@[simp] theorem combineM_left (hc : m.Coprime r) (x : Values m) (y : Values r) :
    lowerM (dvd_mul_right m r) (combineM hc (x,y)) = x :=
  Prod.ext (combineV_left hc x.1 y.1) (combineV_left hc x.2 y.2)

@[simp] theorem combineM_right (hc : m.Coprime r) (x : Values m) (y : Values r) :
    lowerM (dvd_mul_left r m) (combineM hc (x,y)) = y :=
  Prod.ext (combineV_right hc x.1 y.1) (combineV_right hc x.2 y.2)

theorem lower_inj (hc : m.Coprime r) {x y : Points (m*r)}
    (h₁ : lowerV (dvd_mul_right m r) x = lowerV (dvd_mul_right m r) y)
    (h₂ : lowerV (dvd_mul_left r m) x = lowerV (dvd_mul_left r m) y) : x = y := by
  apply (combineV hc).symm.injective
  exact Prod.ext h₁ h₂

theorem same_combined (hc : m.Coprime r) (he : 2 ∣ m) (z : Pair)
    (x : Points m) (y : Points r) :
    same (m*r) z (repV (combineV hc (x,y))) ↔
      same m z (repV x) ∧ modulus (repV y) ≡ modulus z [MOD r] := by
  have h₁ : redV m (repV (combineV hc (x,y))) = redV m (repV x) := by
    rw [← lower_redV (dvd_mul_right m r),red_repV,combineV_left,red_repV]
  have h₂ : redV r (repV (combineV hc (x,y))) = redV r (repV y) := by
    rw [← lower_redV (dvd_mul_left r m),red_repV,combineV_right,red_repV]
  unfold same
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc,redV_of_dvd h₁ he]
  have hn₁ := norm_equiv h₁
  have hn₂ := norm_equiv h₂
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨⟨hn₁.symm.trans a,c⟩,hn₂.symm.trans b⟩
  · rintro ⟨⟨a,c⟩,b⟩
    exact ⟨⟨hn₁.trans a,hn₂.trans b⟩,c⟩

open Classical in
def normMultiplicity (m : ℕ) [NeZero m] (z : Pair) :=
  (univ.filter (fun y : Points m => modulus (repV y) ≡ modulus z [MOD m])).card

theorem normMultiplicity_pos (m : ℕ) [NeZero m] (z : Pair) : 0 < normMultiplicity m z := by
  unfold normMultiplicity
  exact card_pos.mpr ⟨redV m z,mem_filter.mpr ⟨mem_univ _,norm_equiv (red_repV _)⟩⟩

theorem total_coprime (hc : m.Coprime r) (he : 2 ∣ m) (z : Pair)
    {F : Pair → ℂ} (hf : period m F) :
    total (m*r) F z = (normMultiplicity r z:ℂ) * total m F z := by
  classical
  unfold total
  rw [← Equiv.sum_comp (combineV hc),Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h (y : Points r) : F (repV (combineV hc (x,y))) = F (repV x) := by
    apply period_red hf
    rw [← lower_redV (dvd_mul_right m r),red_repV,combineV_left,red_repV]
  by_cases hx : same m z (repV x)
  · simp only [h,same_combined hc he,hx,true_and,ite_true,← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  · simp [same_combined hc he,hx]

theorem refine_coprime (hc : m.Coprime r) (he : 2 ∣ m) (z : Pair)
    {F : Pair → ℂ} (hf : period m F) :
    projectAt m F z = projectAt (m*r) F z := by
  rw [projectAt,projectAt,total_coprime hc he z hf,
    total_coprime hc he z (F := fun _ => 1) (by intro; intros; rfl)]
  exact (mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (normMultiplicity_pos _ _).ne')).symm


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelPrecision -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- The atomwise projection agrees with its value at every sufficiently
   divisible pair precision, also when the other test adds new primes. -/

namespace Columns

variable {m d u k : ℕ}

theorem refine_any [NeZero m] [NeZero k] (he : 2 ∣ d) (hd : 0 < d)
    (hdm : 4*d*u ∣ m) (hm : supported d m) (hk : m ∣ k)
    {z : Pair} (hz : Part d (modulus z) u) {F : Pair → ℂ} (hf : period d F) :
    projectAt m F z = projectAt k F z := by
  obtain ⟨b,hb⟩ := Part.exists_of_pos hd (NeZero.pos k)
  have hb' : NeZero b := ⟨hb.1.ne'⟩
  have hmb : m ∣ b := by
    refine hb.dominates (NeZero.pos m) ?_ hk
    intro p h
    obtain ⟨hp,hpm,_⟩ := Nat.mem_primeFactors.mp h
    exact hp.mem_primeFactors (hm p hp hpm) hd.ne'
  have hdm' : d ∣ b :=
    (((dvd_mul_left d 4).trans (dvd_mul_right _ u)).trans hdm).trans hmb
  have h₁ := refine_supported he hdm hmb (supported.part hb) hz hf
  obtain ⟨c,hc,hcop⟩ := hb.2.2
  have hc' : NeZero c :=
    ⟨(Nat.pos_of_dvd_of_pos ⟨b,hc.trans (mul_comm _ _)⟩ (NeZero.pos k)).ne'⟩
  have hbC : b.Coprime c := ((supported.part hb).coprime hcop).symm
  subst k
  exact h₁.trans (refine_coprime hbC (he.trans hdm') z (period_mono hf hdm'))

theorem large_dvd {a b : ℕ} (h : a ∣ b) : large a ∣ large b :=
  mul_dvd_mul (mul_dvd_mul h h) (dvd_refl _)

theorem assignment_mean [NeZero m] {r : Residue} (he : denominator r ∣ d)
    (hd : 1 < d) (hm : d*u ∣ m) {z : Pair} (hz : Part d (modulus z) u) :
    assignment.P r z =
      mean (classOf (even_large m)) (r.eval ∘ repV) (redV (large m) z) := by
  have h₀ := hz.pos hd
  have ha := entire_part (denominator_pos r) h₀
  have hA : atomPrecision r z ∣ m :=
    (mul_dvd_mul he (Part.supported (by omega : 0 < d) ha he hz)).trans hm
  have hsup : supported (denominator r) (atomPrecision r z) :=
    (supported.reflexive _).mul (supported.part ha)
  have hbase : 4*denominator r*entire (denominator r) (modulus z) ∣
      large (atomPrecision r z) := by
    rw [mul_assoc]
    exact ⟨atomPrecision r z,by unfold large atomPrecision; ring⟩
  rw [← projectAt_eq (even_large m)]
  change residueValue r z = _
  rw [residueValue,ite_eq_right h₀.ne']
  exact refine_any (atom_even r) (denominator_pos r) hbase (hsup.large' (atom_even r))
    (large_dvd hA) ha (period_mono r.periodic (dvd_mul_left _ _))

theorem content_points (C : M ℤ) (m : ℕ) :
    depth m C ∣ modulus (points C).1 := by
  obtain ⟨h₁,h₂⟩ := depth_divides m C
  obtain ⟨hp,hq⟩ := dvd_content.mp h₁
  obtain ⟨hr,hs⟩ := dvd_content.mp h₂
  rw [← Int.natCast_dvd_natCast,modulus_int]
  exact dvd_add (dvd_pow (dvd_add hp hs) (by decide : 2 ≠ 0))
    (dvd_pow (dvd_sub hr hq) (by decide : 2 ≠ 0))

theorem good_of_part [NeZero m] (hd : 0 < d) (hm : d*u ∣ m) (hs : supported d m)
    (C : Values m) (h : Part d (modulus (repV (points C).1)) u) : good m C := by
  let g := depth m (repM C)
  have hg : g ∣ m := depth_dvd _ _
  have hg' : 0 < g := Nat.pos_of_dvd_of_pos hg (NeZero.pos m)
  have hmod : g ∣ modulus (repV (points C).1) := by
    have hnorm : redV m (points (repM C)).1 = redV m (repV (points C).1) := by
      rw [red_repV]
      exact congrArg Prod.fst ((red_points m (repM C)).symm.trans
        (congrArg points (red_repM C)))
    exact ((norm_equiv hnorm).dvd_iff hg).mp (content_points _ _)
  have hu : g ∣ u := by
    refine h.dominates hg' ?_ hmod
    intro p hp
    obtain ⟨hp,hpg,_⟩ := Nat.mem_primeFactors.mp hp
    exact hp.mem_primeFactors (hs p hp (hpg.trans hg)) hd.ne'
  have hdg : d*g ∣ m := (mul_dvd_mul (dvd_refl _) hu).trans hm
  have hdiv : d ∣ m/g := by
    apply Nat.dvd_of_mul_dvd_mul_right hg'
    rwa [Nat.div_mul_cancel hg]
  exact fun p hp hpm => (hs p hp hpm).trans hdiv


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelActive -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Local comparison with arbitrary radial weights at the active primes. -/

namespace Columns

variable {m d u : ℕ} [NeZero m]

def sampleRaw (r t : Residue) (H : Points m → ℂ) (X : Values m) :=
  H X.1 * (r.eval (repV X.1) * conj (t.eval (repV X.2)))

def sampleImage (r t : Residue) (H : Points m → ℂ) (X : Values m) :=
  H X.1 * (assignment.P r (repV X.1) * conj (assignment.P t (repV X.1)))

theorem lower_rep [NeZero d] (hd : d ∣ m) (x : Points m) :
    redV d (repV (lowerV hd x)) = redV d (repV x) := by
  rw [red_repV,← lower_redV hd (repV x),red_repV]

theorem assignment_period {r : Residue} (hr : denominator r ∣ d) {x y : Pair}
    (hp : Part d (modulus x) u) (h : redV (prec d u) x = redV (prec d u) y) :
    assignment.P r x = assignment.P r y :=
  assignment_precise r _ _ hr _ _ hp
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst h))
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd h))

theorem assignment_lift {r : Residue} (hr : denominator r ∣ d) (hd : 1 < d)
    (hm : prec d u ∣ m) (x : Points (large m))
    (hp : Part d (modulus (repV (lowerV (lower_large m) x))) u) :
    assignment.P r (repV (lowerV (lower_large m) x)) =
      mean (classOf (even_large m)) (r.eval ∘ repV) x := by
  have h := lower_rep (lower_large m) x
  have hdu := (prec_dvd d u).trans hm
  have hp' := hp.modEq ((norm_equiv h).of_dvd hdu)
  rw [assignment_period hr hp (redV_of_dvd h hm),assignment_mean (m := m) hr hd hdu hp',
    red_repV]

theorem sum_raw {r t : Residue} (hr : r.d ∣ m) (ht : t.d ∣ m) (H : Points m → ℂ) :
    localSum (sampleRaw r t H) =
    cross (classOf (even_large m)) (H ∘ lowerV (lower_large m))
      (r.eval ∘ repV) (t.eval ∘ repV) := by
  unfold localSum cross
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  change (if classOf (even_large m) x = classOf (even_large m) y then H (lowerV (lower_large m) x) *
    (r.eval (repV (lowerV (lower_large m) x)) * conj (t.eval (repV (lowerV (lower_large m) y))))
    else 0) = _
  rw [lower_period (period_mono r.periodic hr),lower_period (period_mono t.periodic ht)]
  rfl

theorem sum_image {r t : Residue} (hr : denominator r ∣ d) (ht : denominator t ∣ d)
    (hd : 1 < d) (hm : prec d u ∣ m) (H : Points m → ℂ)
    (hp : ∀ x, H x ≠ 0 → Part d (modulus (repV x)) u) :
    localSum (sampleImage r t H) =
    diagonal (classOf (even_large m)) (H ∘ lowerV (lower_large m))
      (mean (classOf (even_large m)) (r.eval ∘ repV))
      (mean (classOf (even_large m)) (t.eval ∘ repV)) := by
  unfold localSum diagonal
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change (if classOf (even_large m) x = classOf (even_large m) y then H (lowerV (lower_large m) x) *
    (assignment.P r (repV (lowerV (lower_large m) x)) *
      conj (assignment.P t (repV (lowerV (lower_large m) x)))) else 0) = _
  by_cases hx : H (lowerV (lower_large m) x) = 0
  · simp only [Function.comp_apply,hx,zero_mul]
  · rw [assignment_lift hr hd hm x (hp _ hx),assignment_lift ht hd hm x (hp _ hx)]
    rfl

theorem active_compare {r t : Residue} (hr : denominator r ∣ d) (ht : denominator t ∣ d)
    (hd : 1 < d) (hm : prec d u ∣ m) (hs : supported d m) (H : Points m → ℂ)
    (hp : ∀ x, H x ≠ 0 → Part d (modulus (repV x)) u)
    (hH : ∀ x y, norm x = norm y → H x = H y) :
    planeSum (fun C => sampleRaw r t H (points C)) =
      planeSum (fun C => sampleImage r t H (points C)) := by
  have hdu := (prec_dvd d u).trans hm
  have hdm := (dvd_mul_right d u).trans hdu
  apply sum_by_fibers
  · intro C h
    apply good_of_part (by omega : 0 < d) hdu hs C
    exact hp _ (left_ne_zero_of_mul h)
  · intro C h
    apply good_of_part (by omega : 0 < d) hdu hs C
    exact hp _ (left_ne_zero_of_mul h)
  · have h₁ := (dvd_mul_left r.d 2).trans (hr.trans hdm)
    have h₂ := (dvd_mul_left t.d 2).trans (ht.trans hdm)
    rw [sum_raw h₁ h₂,sum_image hr ht hd hm H hp]
    apply conditional
    intro x y h
    apply hH
    have he : norm x = norm y := congrArg Prod.fst h
    simpa only [norm,map_add,map_pow,lowerV,mapV] using congrArg (reduce (lower_large m)) he


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelRepresent -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Return from residue rings to the integer representatives of modMean. -/

namespace Columns

variable {m k : ℕ} [NeZero m] [NeZero k]

def labelRep (X : Values m) := label (repV X.1) (repV X.2)

omit [NeZero m] in
theorem red_replica (x : ℤ) (hx : x ∈ Ico (0:ℤ) (m:ℤ)) : ((x:ZMod m).val:ℤ) = x := by
  obtain ⟨h₀,h₁⟩ := mem_Ico.mp hx
  have h : x.toNat < m := by omega
  have he : (x:ZMod m) = (x.toNat:ZMod m) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h₀]
  rw [he,ZMod.val_natCast_of_lt h,Int.toNat_of_nonneg h₀]

theorem rep_mem (x : Points m) : repV x ∈ modSquare m := by
  have h (i : ZMod m) : (i.val:ℤ) ∈ Ico (0:ℤ) (m:ℤ) :=
    mem_Ico.mpr ⟨by positivity,by exact_mod_cast i.val_lt⟩
  exact mem_product.mpr ⟨h _,h _⟩

theorem sum_reps (m : ℕ) [NeZero m] (f : Pair → ℂ) :
    ∑ v ∈ modSquare m, f v = ∑ x : Points m, f (repV x) := by
  symm
  apply sum_bij (fun x _ => repV x)
  · intro x _
    exact rep_mem x
  · intro x _ y _ h
    have he := congrArg (redV m) h
    rwa [red_repV,red_repV] at he
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    exact ⟨redV m z,mem_univ _,Prod.ext (red_replica z.1 h₁) (red_replica z.2 h₂)⟩
  · intros
    rfl

open Classical in
def labelSum (m : ℕ) [NeZero m] (G : Test) :=
  ∑ X : Values m, if primitive X.1 then G (labelRep X) else 0

theorem labelSum_eq (m : ℕ) [NeZero m] (G : Test) :
    (∑ s ∈ modSample m, G s) = labelSum m G := by
  classical
  rw [labelSum,Fintype.sum_prod_type,modSample,sum_map,sum_product,modSlopes,sum_filter,sum_reps m]
  apply sum_congr rfl
  intro x _
  have he : (Int.gcd (repV x).1 (repV x).2).Coprime m ↔ primitive x := by
    rw [← red_repV x,red_primitive,red_repV]
    rfl
  by_cases hx : primitive x
  · rw [ite_eq_left (he.mpr hx),sum_reps m]
    simp only [hx,ite_true]
    rfl
  · rw [ite_eq_right (mt he.mp hx)]
    simp [hx]

theorem primitive_separate (x : Points (m*k)) :
    primitive x ↔ primitive (lowerV (dvd_mul_right m k) x) ∧
      primitive (lowerV (dvd_mul_left k m) x) := by
  rw [← red_repV x]
  generalize repV x = z
  rw [lower_redV,lower_redV,red_primitive,red_primitive,red_primitive,Nat.coprime_mul_iff_right]

open Classical in
theorem labelSum_crt (hc : m.Coprime k) (G : Test) :
    labelSum (m*k) G =
      ∑ Y : Values k, if primitive Y.1 then
        (∑ X : Values m, if primitive X.1 then G (labelRep (combineM hc (X,Y))) else 0)
      else 0 := by
  classical
  rw [labelSum,← Equiv.sum_comp (combineM hc),Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro y _
  have hp (x : Values m) : primitive (combineM hc (x,y)).1 ↔ primitive x.1 ∧ primitive y.1 :=
    (primitive_separate _).trans (by
      change primitive (lowerV _ (combineV hc (x.1,y.1))) ∧
        primitive (lowerV _ (combineV hc (x.1,y.1))) ↔ _
      rw [combineV_left,combineV_right])
  by_cases hy : primitive y.1 <;> simp [hp,hy]

theorem combined_points (hc : m.Coprime k) (X : Values m) (Y : Values k) :
    points (outer (combineM hc (X,Y))) =
      combineM hc (points (outer X),points (outer Y)) := by
  apply (combineM hc).symm.injective
  rw [Equiv.symm_apply_apply]
  have he {a b : ℕ} (h : a ∣ b) (Z : Values b) :
      lowerM h (outer Z) = outer (lowerM h Z) := by
    simp [lowerM,mapM,mapV,outer,scale]
  change (lowerM (dvd_mul_right m k) (points (outer (combineM hc (X,Y)))),
    lowerM (dvd_mul_left k m) (points (outer (combineM hc (X,Y))))) = _
  rw [← lower_points,← lower_points,he,he,combineM_left,combineM_right]

theorem rep_points (X : Values m) :
    let s := labelRep X
    redM m ((s.x,s.y),(s.u,s.v)) = points (outer X) := by
  have he : points (outer (repM X)) =
      (((labelRep X).x,(labelRep X).y),((labelRep X).u,(labelRep X).v)) := by
    simp [points,outer,scale,repM,mapM,repV,mapV,labelRep,label,Label.x,Label.y,Label.u,Label.v,
      mul_comm]
  dsimp only
  rw [← he,← red_points,red_outer,red_repM]


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelTwist -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Hold fixed the component of a rational radial twist at primes not used
   by either residue test. The remaining weight is constant on norm fibers. -/

namespace Columns

variable {m k d u : ℕ} [NeZero m] [NeZero k]

open Classical in
def radialWeight (q : Fraction) (d u : ℕ) (hc : m.Coprime k) (y : Points k) (x : Points m) :=
  if Part d (modulus (repV x)) u then
    phase (q.val * (modulus (repV (combineV hc (x,y))):ℝ))
  else 0

theorem weight_support (q : Fraction) (hc : m.Coprime k) (y : Points k)
    (x : Points m) (h : radialWeight q d u hc y x ≠ 0) : Part d (modulus (repV x)) u := by
  classical
  by_contra h'
  exact h (ite_eq_right h')

theorem rep_norm_mod {x y : Points m} (h : norm x = norm y) :
    modulus (repV x) ≡ modulus (repV y) [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff,← red_norm,← red_norm,red_repV,red_repV,h]

omit [NeZero m] in
theorem lower_norm (hd : d ∣ m) (x : Points m) :
    reduce hd (norm x) = norm (lowerV hd x) := by
  simp only [norm,map_add,map_pow,lowerV,mapV]

theorem combined_norm (hc : m.Coprime k) {x z : Points m} (h : norm x = norm z)
    (y : Points k) : norm (combineV hc (x,y)) = norm (combineV hc (z,y)) := by
  apply (splitResidue hc).injective
  apply Prod.ext
  · change reduce (dvd_mul_right m k) (norm (combineV hc (x,y))) = reduce (dvd_mul_right m k) (norm (combineV hc (z,y)))
    rw [lower_norm,lower_norm,combineV_left,combineV_left,h]
  · change reduce (dvd_mul_left k m) (norm (combineV hc (x,y))) = reduce (dvd_mul_left k m) (norm (combineV hc (z,y)))
    rw [lower_norm,lower_norm,combineV_right,combineV_right]

omit [NeZero m] in
theorem phase_eq {q : Fraction} {a b : ℕ} (hq : q.d ∣ m) (h : a ≡ b [MOD m]) :
    phase (q.val*(a:ℝ)) = phase (q.val*(b:ℝ)) := by
  simpa only [Int.cast_natCast] using q.mod_eq (Int.natCast_modEq_iff.mpr (h.of_dvd hq))

theorem weight_invariant {q : Fraction} (hq : q.d ∣ m*k) (hd : d*u ∣ m)
    (hc : m.Coprime k) (y : Points k) (x z : Points m) (h : norm x = norm z) :
    radialWeight q d u hc y x = radialWeight q d u hc y z := by
  classical
  have h₁ := (rep_norm_mod h).of_dvd hd
  have he : Part d (modulus (repV x)) u ↔ Part d (modulus (repV z)) u :=
    ⟨fun h => h.modEq h₁,fun h => h.modEq h₁.symm⟩
  simp only [radialWeight,he,phase_eq hq (rep_norm_mod (combined_norm hc h y))]

theorem combined_red (hc : m.Coprime k) {x : Points m} {y : Points k} {z : Pair}
    (hz : redV (m*k) z = combineV hc (x,y)) : redV m z = redV m (repV x) := by
  rw [← lower_redV (dvd_mul_right m k),hz,combineV_left,red_repV]

open Classical in
theorem twist_aux {q : Fraction} {s : Label} {d u : ℕ} {h : Prop} (l : ℂ)
    {F : Test} {v : ℂ} (hv : Part d (modulus (s.x,s.y)) u → F s = v)
    (he : Part d (modulus (s.x,s.y)) u ↔ h)
    (hp : phase (q.val * radial s) = l) :
    twist q (mask d u F) s = (if h then l else 0) * v := by
  simp only [twist,mask,number_input,hp]
  by_cases hx : Part d (modulus (s.x,s.y)) u
  · rw [ite_eq_left hx,ite_eq_left (he.mp hx),hv hx]
  · rw [ite_eq_right hx,ite_eq_right (mt he.mpr hx),mul_zero,zero_mul]

theorem twisted_value {q : Fraction} (hq : q.d ∣ m*k) (hd : d*u ∣ m)
    (hc : m.Coprime k) {x : Points m} {y : Points k} {s : Label}
    (hz : redV (m*k) (s.x,s.y) = combineV hc (x,y))
    (F : Test) (v : ℂ) (hv : Part d (modulus (s.x,s.y)) u → F s = v) :
    twist q (mask d u F) s = radialWeight q d u hc y x * v := by
  classical
  have h := (norm_equiv (combined_red hc hz)).of_dvd hd
  have hnorm : radial s = (modulus (s.x,s.y):ℝ) := (modulus_real (s.x,s.y)).symm
  have heZ : redV (m*k) (s.x,s.y) = redV (m*k) (repV (combineV hc (x,y))) :=
    hz.trans (red_repV (combineV hc (x,y))).symm
  have hpq := phase_eq hq (norm_equiv heZ)
  have he : Part d (modulus (s.x,s.y)) u ↔ Part d (modulus (repV x)) u :=
    ⟨fun a => a.modEq h,fun a => a.modEq h.symm⟩
  exact twist_aux (s := s) (q := q) _ hv he
    ((congrArg (fun j : ℝ => phase (q.val*j)) hnorm).trans hpq)


end Columns
end IndependentPowerAudit.Model

end

end

/-! ## ModelExact -/

section

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model

/- Exact matching on one stratum. The coprime component of the radial
   twist remains fixed while the local norm-and-parity identity is applied. -/

namespace Columns

variable {m k d u : ℕ} [NeZero m] [NeZero k]
variable {r t : Residue} {q : Fraction}

theorem raw_match (hr : denominator r ∣ d) (ht : denominator t ∣ d)
    (hm : prec d u ∣ m) (hq : q.d ∣ m*k) (hc : m.Coprime k)
    (X : Values m) (Y : Values k) :
    twist q (mask d u (orig r t)) (labelRep (combineM hc (X,Y))) =
      sampleRaw r t (radialWeight q d u hc (points (outer Y)).1) (points (outer X)) := by
  have h := (rep_points (combineM hc (X,Y))).trans (combined_points hc X Y)
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  let s := labelRep (combineM hc (X,Y))
  have he : redV (m*k) (s.x,s.y) =
      combineV hc ((points (outer X)).1,(points (outer Y)).1) := hx
  have he' : redV (m*k) (s.u,s.v) =
      combineV hc ((points (outer X)).2,(points (outer Y)).2) := hy
  have hdu := (prec_dvd d u).trans hm
  have hdm := (dvd_mul_right d u).trans hdu
  apply twisted_value hq hdu hc he
  intro _
  have h₁ := period_mono r.periodic ((dvd_mul_left r.d 2).trans (hr.trans hdm))
  have h₂ := period_mono t.periodic ((dvd_mul_left t.d 2).trans (ht.trans hdm))
  exact congrArg₂ (fun v w : ℂ => v * conj w) (period_red h₁ (combined_red hc he))
    (period_red h₂ (combined_red hc he'))

theorem image_match (hr : denominator r ∣ d) (ht : denominator t ∣ d)
    (hm : prec d u ∣ m) (hq : q.d ∣ m*k) (hc : m.Coprime k)
    (X : Values m) (Y : Values k) :
    twist q (mask d u (assignment.out r t)) (labelRep (combineM hc (X,Y))) =
      sampleImage r t (radialWeight q d u hc (points (outer Y)).1) (points (outer X)) := by
  have h := (rep_points (combineM hc (X,Y))).trans (combined_points hc X Y)
  have hx := congrArg Prod.fst h
  let s := labelRep (combineM hc (X,Y))
  have he : redV (m*k) (s.x,s.y) =
      combineV hc ((points (outer X)).1,(points (outer Y)).1) := hx
  apply twisted_value hq ((prec_dvd d u).trans hm) hc he
  intro hp
  have hv := redV_of_dvd (combined_red hc he) hm
  exact congrArg₂ (fun v w : ℂ => v * conj w) (assignment_period hr hp hv)
    (assignment_period ht hp hv)

set_option maxHeartbeats 1000000 in
theorem compare_crt (hr : denominator r ∣ d) (ht : denominator t ∣ d)
    (hd : 1 < d) (hm : prec d u ∣ m) (hs : supported d m)
    (hq : q.d ∣ m*k) (hc : m.Coprime k) :
    modMean (m*k) (twist q (mask d u (orig r t))) =
      modMean (m*k) (twist q (mask d u (assignment.out r t))) := by
  classical
  rw [modMean,modMean,labelSum_eq,labelSum_eq,labelSum_crt hc,labelSum_crt hc]
  congr 1
  apply sum_congr rfl
  intro Y _
  split
  · simp only [raw_match hr ht hm hq hc,image_match hr ht hm hq hc]
    exact active_compare hr ht hd hm hs (radialWeight q d u hc (points (outer Y)).1)
      (weight_support q hc _) (weight_invariant hq ((prec_dvd _ _).trans hm) hc _)
  · rfl

theorem exact_supported (hr : denominator r ∣ d) (ht : denominator t ∣ d)
    (hd : 1 < d) (hu : 0 < u) (hs : supported d u) (q : Fraction) :
    modMean (q.d * prec d u) (twist q (mask d u (orig r t))) =
      modMean (q.d * prec d u) (twist q (mask d u (assignment.out r t))) := by
  have hd' : 0 < d := by omega
  obtain ⟨b,hb⟩ := Part.exists_of_pos hd' q.pos
  obtain ⟨k,hk,hc⟩ := hb.2.2
  let m := b * prec d u
  have h₀ : q.d * prec d u = m*k := by rw [hk]; unfold m; ring
  have he : 2 ∣ d := (atom_even r).trans hr
  have h₂ := supported.of_dvd he
  have hm : supported d m := (supported.part hb).mul (by
    unfold prec
    rw [sq]
    exact ((show supported d 4 from h₂.mul h₂).mul (supported.reflexive _)).mul (hs.mul hs))
  have hmp : NeZero m := ⟨(Nat.mul_pos hb.1 (show 0 < prec d u by unfold prec; positivity)).ne'⟩
  have hkp : NeZero k :=
    ⟨(Nat.pos_of_dvd_of_pos ⟨b,hk.trans (mul_comm _ _)⟩ q.pos).ne'⟩
  rw [h₀]
  exact compare_crt hr ht hd (dvd_mul_left _ _) hm (by rw [← h₀]; exact dvd_mul_right _ _)
    (hm.coprime hc).symm

theorem assignment_exact : Exact assignment := by
  classical
  intro r t u hu q
  let d := joint r t
  by_cases hs : supported d u
  · exact exact_supported (joint_left r t) (joint_right r t) (joint_pos r t) hu hs q
  · have h (F : Test) : mask (joint r t) u F = 0 := by
      funext s
      exact ite_eq_right (fun hp => hs (supported.part hp))
    rw [h,h]

theorem finite_projection : ∃ W : FiniteProjection, Precise W ∧ Exact W :=
  ⟨assignment,assignment_precise,assignment_exact⟩


end Columns
end IndependentPowerAudit.Model

end

end
