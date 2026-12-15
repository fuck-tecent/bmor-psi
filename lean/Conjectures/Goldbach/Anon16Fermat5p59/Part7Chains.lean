import Conjectures.Goldbach.Anon16Fermat5p59.Part6Comparison

/- Adapted from Anon16Fermat5p37, Part9Classes, Part9Origin, Part9Window. -/

/- Dyadic descent on the monic chart. See Stoll, arXiv 1506.04286,
Lemmas 8.3 and 8.4 and Proposition 8.5, and the integral ideal method
in kkkkkkyle's Anon16Fermat5p13 A088, A111, A112 and A113. -/
noncomputable section
namespace F559Curve
open NumberField IsDedekindDomain F513Half.Ideals F537Curve.Ideals
open scoped NumberField
local instance : Fact (Irreducible f) := ⟨irr⟩

def pt (x y : ℚ) := pointIdeal f (5*x) (5^30*y/2)

def origin (x y : ℚ) : Disk → Ideal A
  | .pole => pt x y
  | .pos => pt x y * pt 1 (-1)
  | .neg => pt x y * pt 1 1

def InDisk (x y : ℚ) (k : ℕ) : Disk → Prop
  | .pole => padicValRat 2 x = -(2*(k:ℤ))
  | .pos => padicValRat 2 (x-1) = k ∧ ‖((y-1 : ℚ) : Padic 2)‖ ≤ (1:ℝ)/4
  | .neg => padicValRat 2 (x-1) = k ∧ ‖((y+1 : ℚ) : Padic 2)‖ ≤ (1:ℝ)/4

structure Start (x y : ℚ) (k : ℕ) (d : Disk) : Prop where
  curve : 5*y^2 = 4*x^59+1
  other : x ≠ 1
  pos : 0 < k
  disk : InDisk x y k d

private theorem finiteDisk {x y : PadicInt 2} (he : 5*y^2 = 4*x^59+1) :
    ‖x-1‖ < 1 ∧ (‖y-1‖ ≤ (1:ℝ)/4 ∨ ‖y+1‖ ≤ (1:ℝ)/4) := by
  let φ : PadicInt 2 →+* ZMod 8 := PadicInt.toZModPow 3
  have hr := congrArg φ he
  rw [map_mul,map_ofNat,map_pow,map_add,map_mul,map_ofNat,map_pow,map_one] at hr
  have htest : ∀ a b : ZMod 8, 5*b^2 = 4*a^59+1 →
      4*(a-1) = 0 ∧ (2*(b-1) = 0 ∨ 2*(b+1) = 0) := by decide
  obtain ⟨hx,hy⟩ := htest _ _ hr
  have hsmall (z : PadicInt 2) (hz : φ z = 0) : ‖z‖ ≤ (1:ℝ)/8 := by
    have hm : z ∈ RingHom.ker (PadicInt.toZModPow (p:=2) 3) := hz
    rw [PadicInt.ker_toZModPow, ←PadicInt.norm_le_pow_iff_mem_span_pow] at hm
    norm_num at hm ⊢
    exact hm
  have ht : ‖(2:PadicInt 2)‖ = (1:ℝ)/2 := by simpa [one_div] using PadicInt.norm_p (p:=2)
  have hs (z : PadicInt 2) (hz : 2*φ z = 0) : ‖z‖ ≤ (1:ℝ)/4 := by
    have hb := hsmall (2*z) (by rw [map_mul,map_ofNat,hz])
    rw [norm_mul,ht] at hb
    linarith
  constructor
  · have hb := hsmall (4*(x-1)) (by rw [map_mul,map_ofNat,map_sub,map_one,hx])
    rw [norm_mul,show (4:PadicInt 2) = 2^2 by norm_num,norm_pow,ht] at hb
    linarith
  · exact hy.imp (fun h => hs _ (by rw [map_sub,map_one,h]))
      (fun h => hs _ (by rw [map_add,map_one,h]))

theorem start_exists {x y : ℚ} (h : 5*y^2 = 4*x^59+1) (hx : x ≠ 1) :
    ∃ k d, Start x y k d := by
  have h5 : padicValRat 2 (5:ℚ) = 0 := by
    rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
    rfl
  have h4 : padicValRat 2 (4:ℚ) = 2 := by
    have h2 : padicValRat 2 (2:ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by decide)
    rw [show (4 : ℚ) = 2 ^ 2 from by norm_num, padicValRat.pow, h2]
    norm_num
  have hy : y ≠ 0 := by
    intro hz
    have he : 4*x^59 = -1 := by rw [hz] at h; linarith
    have hx0 : x ≠ 0 := by intro e; norm_num [e] at he
    have hv := congrArg (padicValRat 2) he
    rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hx0),h4,padicValRat.pow,
      padicValRat.neg,padicValRat.one] at hv
    omega
  have hs : 4*x^59+1 ≠ 0 := h ▸ mul_ne_zero (by norm_num) (pow_ne_zero _ hy)
  have hv := congrArg (padicValRat 2) h
  rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hy),h5,padicValRat.pow] at hv
  rcases lt_or_ge (padicValRat 2 x) 0 with ht|ht
  · have hx0 : x ≠ 0 := by intro e; simp [e] at ht
    have he : padicValRat 2 (4*x^59) = 2+59*padicValRat 2 x := by
      rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hx0),h4,padicValRat.pow]; norm_num
    rw [padicValRat.add_eq_of_lt hs (mul_ne_zero (by norm_num) (pow_ne_zero _ hx0))
      one_ne_zero (by rw [he,padicValRat.one];omega),he] at hv
    refine ⟨(-padicValRat 2 x / 2).toNat,.pole,h,hx,by omega,?_⟩
    unfold InDisk
    omega
  · have hu : 0 ≤ padicValRat 2 (4*x^59) := by
      by_cases hx0 : x = 0
      · simp [hx0]
      rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hx0),h4,padicValRat.pow]
      omega
    have hmin := padicValRat.min_le_padicValRat_add (p:=2) hs
    rw [padicValRat.one] at hmin
    let a : PadicInt 2 := ⟨x,by change ‖(x:Padic 2)‖ ≤ 1; rw [Padic.norm_le_one_iff_val_nonneg,Padic.valuation_ratCast];exact ht⟩
    let b : PadicInt 2 := ⟨y,by change ‖(y:Padic 2)‖ ≤ 1; rw [Padic.norm_le_one_iff_val_nonneg,Padic.valuation_ratCast];omega⟩
    have he : 5*b^2 = 4*a^59+1 := by
      apply Subtype.ext
      change (5:Padic 2)*(y:Padic 2)^2 = 4*(x:Padic 2)^59+1
      exact_mod_cast h
    obtain ⟨ha,hb⟩ := finiteDisk he
    have hn : ‖((x-1:ℚ):Padic 2)‖ < 1 := by rw [Rat.cast_sub,Rat.cast_one];exact ha
    have hd : ((x-1:ℚ):Padic 2) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hx
    rw [Padic.norm_eq_zpow_neg_valuation hd,Padic.valuation_ratCast] at hn
    have hp : 0 < padicValRat 2 (x-1) := by
      by_contra! hh
      exact hn.not_ge (one_le_zpow₀ (by norm_num) (by omega))
    rcases hb with hb|hb
    · refine ⟨(padicValRat 2 (x-1)).toNat,.pos,h,hx,by omega,by
        exact ⟨by omega,by rw [Rat.cast_sub,Rat.cast_one];exact hb⟩⟩
    · refine ⟨(padicValRat 2 (x-1)).toNat,.neg,h,hx,by omega,by
        exact ⟨by omega,by rw [Rat.cast_add,Rat.cast_one];exact hb⟩⟩

/-- Equality of ideal classes after clearing denominators. -/
def Same (I J : Ideal A) : Prop :=
  ∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * I = Ideal.span {b} * J

/-- The sign alternates because HasHalf uses a product with a square. -/
inductive Chain (I : Ideal A) : ℕ → Pair → Prop where
  | base {P : Pair} (e : Same I P.ideal) : Chain I 0 P
  | step {n : ℕ} {P Q : Pair} (prev : Chain I n P)
      (e : Same (P.ideal * Q.ideal^2) 1) : Chain I (n+1) Q

/- Hermite normal form adapted from kkkkkkyle's Anon16Fermat5p13 A114. -/
open Polynomial
namespace Ideals
open Submodule.IsPrincipal

def imIdeal {f : ℚ[X]} (I : Ideal (Curve f)) : Ideal ℚ[X] := by
  refine { carrier := {b | ∃ z ∈ I, z.im = b}, zero_mem' := ⟨0,I.zero_mem,rfl⟩, add_mem' := ?_, smul_mem' := ?_ }
  · rintro x y ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,I.add_mem hz hw,rfl⟩
  · rintro a b ⟨z,hz,rfl⟩
    refine ⟨embed f a*z,I.mul_mem_left _ hz,?_⟩
    change a*z.im+0*z.re+0*0*z.im=a*z.im
    ring

theorem spanPairHNF {f : ℚ[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ (a b : ℚ[X]) (z : Curve f), b ≠ 0 ∧ z.im = b ∧ b ∣ a ∧ b ∣ z.re ∧
      (∀ t, embed f t ∈ I ↔ a ∣ t) ∧ I = Ideal.span {embed f a,z} := by
  let a := generator (I.comap (embed f))
  let b := generator (imIdeal I)
  have ha : ∀ t, embed f t ∈ I ↔ a ∣ t :=
    fun _ => mem_iff_generator_dvd (I.comap (embed f))
  have hb : ∀ z ∈ I, b ∣ z.im :=
    fun z hz => (mem_iff_generator_dvd (imIdeal I)).mp ⟨z,hz,rfl⟩
  have hb' : ∀ z ∈ I, b ∣ z.re := by
    intro z hz
    have hh := hb _ (I.mul_mem_left (⟨0,1⟩ : Curve f) hz)
    change b ∣ 0*z.im+1*z.re+0*1*z.im at hh
    simpa using hh
  have h0 : b ≠ 0 := by
    intro e
    apply hi
    apply le_antisymm _ bot_le
    intro z hz
    rw [Submodule.mem_bot]
    apply QuadraticAlgebra.ext
    · exact zero_dvd_iff.mp ((congrArg (fun q : ℚ[X] => q ∣ z.re) e).mp (hb' z hz))
    · exact zero_dvd_iff.mp ((congrArg (fun q : ℚ[X] => q ∣ z.im) e).mp (hb z hz))
  obtain ⟨z,hz,hz'⟩ := (show ∃ z ∈ I, z.im = b from generator_mem (imIdeal I))
  have ha' := (ha a).mpr (dvd_refl _)
  refine ⟨a,b,z,h0,hz',hb' _ ha',hb' z hz,ha,?_⟩
  apply le_antisymm
  · intro t ht
    obtain ⟨c,hc⟩ := hb t ht
    let w := t - embed f c * z
    have hw : w ∈ I := I.sub_mem ht (I.mul_mem_left _ hz)
    have he : embed f w.re = w := by
      apply QuadraticAlgebra.ext
      · rfl
      · change 0=t.im-(c*z.im+0*z.re+0*0*z.im)
        rw [hc,hz'];ring
    have hw' := (ha w.re).mp (he.symm ▸ hw)
    obtain ⟨d,hd⟩ := hw'
    rw [hd,map_mul] at he
    exact Ideal.mem_span_pair.mpr ⟨embed f d,embed f c,by rw [mul_comm,he];unfold w;ring⟩
  · rw [Ideal.span_le]
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact ha'
    · exact hz

theorem normalPair {f : ℚ[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ b u v : ℚ[X], b ≠ 0 ∧ u ∣ f-v^2 ∧
      I = Ideal.span {embed f b} * pairIdeal f u v := by
  obtain ⟨a,b,z,hb,hz,⟨u,hu⟩,⟨w,hw⟩,ha,hI⟩ := spanPairHNF I hi
  let v := -w
  have he : z = embed f b * sectionY f v := by
    apply QuadraticAlgebra.ext
    · change z.re=b*(-v)+f*0*1
      rw [hw];unfold v;ring
    · change z.im=b*1+0*(-v)+0*0*1
      rw [hz];ring
  refine ⟨b,u,v,hb,?_,?_⟩
  · have hl : (sectionY f v)*star (sectionY f v)=embed f (v^2-f) := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      apply congrArg (embed f)
      rw [QuadraticAlgebra.norm_def]
      change (-v)*(-v)+0*(-v)*1-f*1*1=v^2-f
      ring
    have hz' : z ∈ I := by rw [hI]; exact Ideal.subset_span (by simp)
    have hh := I.mul_mem_right (star (sectionY f v)) hz'
    rw [he,mul_assoc,hl,← map_mul] at hh
    have hd := (ha _).mp hh
    rw [hu] at hd
    exact dvd_sub_comm.mp ((mul_dvd_mul_iff_left hb).mp hd)
  · rw [hI,he,hu,map_mul]
    unfold pairIdeal
    rw [Ideal.span_insert,Ideal.span_insert (embed f u),Ideal.mul_sup,
      Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton]


theorem pairNormalize (f u v : ℚ[X]) : pairIdeal f u v = pairIdeal f (normalize u) v := by
  have he : Ideal.span {embed f u} = Ideal.span {embed f (normalize u)} := by
    apply le_antisymm
    · exact Ideal.span_singleton_le_span_singleton.mpr (map_dvd (embed f) (normalize_dvd_iff.mpr dvd_rfl))
    · exact Ideal.span_singleton_le_span_singleton.mpr (map_dvd (embed f) (dvd_normalize_iff.mpr dvd_rfl))
  unfold pairIdeal
  rw [Ideal.span_insert,Ideal.span_insert (embed f (normalize u)),he]



theorem splitSpan {R : Type*} [CommRing R] {a b : R} (hc : IsCoprime a b) (c : R) :
    Ideal.span {a*b,c} = Ideal.span {a,c} * Ideal.span {b,c} := by
  rw [Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with hx|hx
    · subst x; exact Ideal.subset_span (by simp)
    subst x
    obtain ⟨r,s,h⟩ := hc
    have he : r * (a*c) + s * (c*b) = c := by linear_combination c*h
    have hm := (show r*(a*c)+s*(c*b) ∈ Ideal.span {a*b,a*c,c*b,c*c} from
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    rw [he] at hm
    exact hm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

theorem stripY (t w : ℚ[X]) (hc : IsCoprime f t) :
    pairIdeal f (f*t) (f*w) = Ideal.span {sectionY f 0} * pairIdeal f t (f*w) := by
  let Y := sectionY f 0
  have he : embed f f = Y*Y := by
    apply QuadraticAlgebra.ext <;> simp [Y,sectionY,embed]
  have hv : sectionY f (f*w) = Y - embed f f * embed f w := by
    rw [←map_mul];apply QuadraticAlgebra.ext <;> simp [Y,sectionY,embed]
  unfold pairIdeal
  rw [map_mul,splitSpan (hc.map (embed f))]
  congr 1
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · rw [he];exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [Y]))
    · rw [hv,he]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp [Y]))
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [Y]))))
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_pair.mpr ⟨embed f w,1,by rw [hv];change _ = Y; ring⟩

end Ideals

open Polynomial

theorem curveNormNe {f : ℚ[X]} (hd : f.natDegree=59) {z : Curve f} (hz : z ≠ 0) :
    QuadraticAlgebra.norm z ≠ 0 := by
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have hh : z.re^2=f*z.im^2 := by linear_combination h
  by_cases he : z.im=0
  · have he' : z.re = 0 := by
      by_contra h'
      exact pow_ne_zero 2 h' (by rw [hh,he];ring)
    exact hz (QuadraticAlgebra.ext he' he)
  have hf : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hd;omega
  have hh' := congrArg natDegree hh
  rw [natDegree_pow,natDegree_mul hf (pow_ne_zero 2 he),hd,natDegree_pow] at hh'
  omega

theorem curveMulNe {f : ℚ[X]} (hd : f.natDegree=59) {z w : Curve f} (hz : z ≠ 0) (hw : w ≠ 0) :
    z*w ≠ 0 := by
  intro h
  have hh := congrArg QuadraticAlgebra.norm h
  rw [map_mul,QuadraticAlgebra.norm_zero] at hh
  exact mul_ne_zero (curveNormNe hd hz) (curveNormNe hd hw) hh

open Ideals

/-- Use the Hermite normal form of A114. If f divides the first
coordinate, strip the principal ramification divisor generated by Y. -/
theorem represent (I : Ideal A) (hne : I ≠ ⊥) : ∃ P : Pair, Same I P.ideal := by
  obtain ⟨b,u,v,hb,hu,he⟩ := normalPair I hne
  have h0 : u ≠ 0 := by
    apply ne_zero_of_dvd_ne_zero _ hu
    intro h
    have hh := congrArg natDegree (sub_eq_zero.mp h)
    rw [degree,natDegree_pow] at hh
    omega
  have hn : embed f b ≠ 0 := fun h => hb (congrArg QuadraticAlgebra.re h)
  have finish (a : A) (t : ℚ[X]) (ha : a ≠ 0) (ht : t ≠ 0) (hc : IsCoprime f t)
      (hd : t ∣ f-v^2) (hi : I = Ideal.span {a} * pairIdeal f t v) :
      ∃ P : Pair, Same I P.ideal := by
    have hc' : IsCoprime f (normalize t) := by
      apply of_not_not
      rw [←irr.dvd_iff_not_isCoprime,dvd_normalize_iff,irr.dvd_iff_not_isCoprime]
      exact not_not_intro hc
    refine ⟨⟨normalize t,v,monic_normalize ht,hc',normalize_dvd_iff.mpr hd⟩,1,a,
      one_ne_zero,ha,?_⟩
    rw [Ideal.span_singleton_one,Ideal.top_mul,hi,pairNormalize f t v];rfl
  rcases irr.isCoprime_or_dvd u with hc|⟨t,ht⟩
  · exact finish _ _ hn h0 hc hu he
  rw [ht] at hu he h0
  have hd : f ∣ v^2 := by
    have hdv : f ∣ f-v^2 := dvd_trans (dvd_mul_right _ _) hu
    simpa using dvd_sub (dvd_refl f) hdv
  obtain ⟨w,hw⟩ := irr.prime.dvd_of_dvd_pow hd
  have hc : IsCoprime f t := by
    obtain ⟨g,hg⟩ := hu
    rw [hw] at hg
    refine ⟨w^2,g,mul_left_cancel₀ irr.ne_zero ?_⟩
    linear_combination -hg
  apply finish (embed f b * sectionY f 0) t
    (curveMulNe degree hn (fun h => one_ne_zero
      (show (1:ℚ[X]) = 0 from congrArg QuadraticAlgebra.im h)))
    (right_ne_zero_of_mul h0) hc (dvd_trans (dvd_mul_left _ _) hu)
  rw [he,hw,stripY t w hc,←mul_assoc,Ideal.span_singleton_mul_span_singleton]

theorem pt_nonzero (x y : ℚ) : ∃ z : A, z ∈ pt x y ∧ z ≠ 0 :=
  ⟨linear f (5^30*y/2),Ideal.subset_span (by simp),
    fun e => one_ne_zero (show (1:ℚ[X]) = 0 from congrArg QuadraticAlgebra.im e)⟩

theorem initial {x y : ℚ} {k : ℕ} {d : Disk} (h : Start x y k d) :
    origin x y d ≠ ⊥ := by
  obtain ⟨u,hu,hu0⟩ := pt_nonzero x y
  have hmul (z : ℚ) : pt x y * pt 1 z ≠ ⊥ := by
    obtain ⟨v,hv,hv0⟩ := pt_nonzero 1 z
    intro he
    have hm := Ideal.mul_mem_mul hu hv
    rw [he,Submodule.mem_bot] at hm
    exact curveMulNe degree hu0 hv0 hm
  cases d with
  | pole =>
    intro he
    change pt x y = ⊥ at he
    rw [he,Submodule.mem_bot] at hu
    exact hu0 hu
  | pos => exact hmul _
  | neg => exact hmul _

theorem advance {I : Ideal A} {n : ℕ} {P : Pair}
    (c : Chain I n P) (hh : HasHalf P.ideal) : ∃ Q, Chain I (n+1) Q := by
  obtain ⟨J,s,hs,he⟩ := hh
  have hj : J ≠ ⊥ := by
    intro h
    rw [h,sq,Ideal.bot_mul,Ideal.mul_bot] at he
    exact hs (Ideal.span_singleton_eq_bot.mp he.symm)
  obtain ⟨Q,a,b,ha,hb,eq⟩ := represent J hj
  refine ⟨Q,c.step ?_⟩
  have hn : ∀ r t : A, r ≠ 0 → t ≠ 0 → r*t ≠ 0 := fun _ _ => curveMulNe degree
  refine ⟨b^2,a^2*s,by rw [sq]; exact hn _ _ hb hb,
    hn _ _ (by rw [sq]; exact hn _ _ ha ha) hs,?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton,← he,mul_one,
    ← Ideal.span_singleton_pow,← Ideal.span_singleton_pow,
    mul_left_comm,← mul_pow,← eq,mul_pow,mul_left_comm]


open F559Half F559Half.COverlap F559Half.CLocalTwo
open F559Half.LocalTwo (B up down upP)
local instance : IsDomain A := rationalDomain

variable {I J K L : Ideal A}

theorem Same.refl (I : Ideal A) : Same I I := ⟨1,1,one_ne_zero,one_ne_zero,rfl⟩
theorem Same.symm (h : Same I J) : Same J I := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  exact ⟨b,a,hb,ha,e.symm⟩

theorem Same.trans (h : Same I J) (g : Same J K) : Same I K := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨c,d,hc,hd,r⟩ := g
  refine ⟨c*a,b*d,mul_ne_zero hc ha,mul_ne_zero hb hd,?_⟩
  rw [←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_mul_span_singleton,
    mul_assoc,e,mul_left_comm,r,mul_assoc]

theorem Same.mul (h : Same I J) (g : Same K L) : Same (I*K) (J*L) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨c,d,hc,hd,r⟩ := g
  refine ⟨a*c,b*d,mul_ne_zero ha hc,mul_ne_zero hb hd,?_⟩
  rw [←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_mul_span_singleton,
    mul_mul_mul_comm,e,r,mul_mul_mul_comm]

theorem Same.pow (h : Same I J) (n : ℕ) : Same (I^n) (J^n) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  exact ⟨a^n,b^n,pow_ne_zero _ ha,pow_ne_zero _ hb,by
    rw [←Ideal.span_singleton_pow,←Ideal.span_singleton_pow,←mul_pow,←mul_pow,e]⟩

theorem Same.principal {a : A} (ha : a ≠ 0) : Same (Ideal.span {a}) 1 :=
  ⟨1,a,one_ne_zero,ha,by rw [Ideal.span_singleton_one,Ideal.top_mul,mul_one]⟩

theorem Same.cancel (h : Same (I*J) 1) (g : Same (I*K) 1) : Same J K := by
  have e := (Same.refl J).mul g.symm
  rw [mul_one,mul_left_comm,←mul_assoc] at e
  have r := h.mul (Same.refl K)
  rw [one_mul] at r
  exact e.trans r

def bar (I : Ideal A) := I.map (conjugate f)
theorem Same.barMap (h : Same I J) : Same (bar I) (bar J) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  have he := congrArg (Ideal.map (conjugate f)) e
  rw [Ideal.map_mul,Ideal.map_mul,Ideal.map_span,Ideal.map_span,
    Set.image_singleton,Set.image_singleton] at he
  exact ⟨_,_,(map_ne_zero_iff _ (conjugate f).injective).mpr ha,
    (map_ne_zero_iff _ (conjugate f).injective).mpr hb,he⟩

theorem Pair.cancel (P : Pair) : Same (P.ideal * bar P.ideal) 1 := by
  have h : embed f P.u ≠ 0 := fun he => P.mu.ne_zero (congrArg QuadraticAlgebra.re he)
  unfold bar Pair.ideal
  rw [F559Half.Ideals.pair_conj (f:=f) sep11 P.div]
  exact Same.principal h

theorem Chain.classRel {n : ℕ} {P : Pair} (c : Chain I n P) :
    Same I (P.ideal^(2^n)) ∨ Same I ((bar P.ideal)^(2^n)) := by
  induction c with
  | base h => left; simpa using h
  | @step n P Q _ h ih =>
    have r := P.cancel.cancel h
    have q := r.barMap
    have hb : bar (bar P.ideal) = P.ideal := doubleBar _
    have hp : bar (Q.ideal^2) = (bar Q.ideal)^2 := Ideal.map_pow _ _ _
    rw [hb,hp] at q
    rw [pow_succ',pow_mul,pow_mul]
    exact ih.symm.imp (fun a => a.trans (r.pow _)) (fun a => a.trans (q.pow _))

theorem goodPower (h : Good I) (n : ℕ) : Good (I^n) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p^n,hp.pow n,by rw [map_pow,map_pow]; exact Ideal.pow_mem_pow he _⟩

theorem normalizeSame (h : I ≠ ⊥) : ∃ J : Ideal A, Good J ∧ Same J I := by
  obtain ⟨J,p,a,hp,hm,ha,he⟩ := normalizeIdeal I h
  exact ⟨J,⟨p,hp,hm⟩,a,_,ha,affineNe hp,he⟩

theorem principalOfSame (h : Same I 1) : ∃ t : A, t ≠ 0 ∧ I = Ideal.span {t} := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  rw [mul_one] at he
  exact dividePrincipal _ ha hb he

theorem transferPower {L I : Ideal Rational} {m : ℕ} {u : Integral} {s : Rational}
    (heq : L^m = Ideal.span {s} * I) (hg : Ideal.span {s} = Ideal.span {inc u})
    (hu : red u ≠ 0) : (L.comap inc)^m = Ideal.span {u} * (I.comap inc) := by
  rw [←contractPow,heq,contractMul,hg,contractPrimitive hu]

theorem liftPower {p : B[X]} (hp : p.Monic) (hi : Pinned I p)
    {m : ℕ} (hm : 0 < m) (hj : J ≠ ⊥) (he : Same I (J^m)) :
    ∃ (L : Ideal A) (u : Integral), Good L ∧ Same L J ∧ red u ≠ 0 ∧
      (∃ q : B[X], q.Monic ∧ u ∣ affine q) ∧
      (L.comap inc)^m = Ideal.span {u} * (I.comap inc) := by
  obtain ⟨R,hR,hr⟩ := normalizeSame hj
  have hI := hi.good hp
  have hB : Good (bar I) := hi.conj.good hp
  have hc : Same (I * bar I) 1 := by
    rw [show I * bar I = (Ideal.span {inc (affine p)} : Ideal A) from hi]
    exact Same.principal (affineNe hp)
  have hg := ((hr.pow m).trans he.symm).mul (Same.refl (bar I))
  have hL := hR.mul (hI.mul hB)
  have hl := hr.mul hc
  rw [mul_one] at hl
  let L := R * (I * bar I)
  have hs : Same (R^m * bar I * (I * bar I)^(m-1)) 1 := by
    simpa only [one_pow,one_mul] using (hg.trans hc).mul (hc.pow (m-1))
  obtain ⟨s,hs0,hs'⟩ := principalOfSame hs
  have hgs : Good (Ideal.span {s} : Ideal A) := by
    rw [←hs']
    exact ((goodPower hR _).mul hB).mul (goodPower (hI.mul hB) _)
  have heq : L^m = Ideal.span {s} * I := by
    unfold L
    rw [←hs',mul_pow,show (I*bar I)^m = (I*bar I)^(m-1)*(I*bar I) by
      rw [←pow_succ,Nat.sub_add_cancel hm]]
    ac_rfl
  obtain ⟨u,hu,hg'⟩ := primitiveGenerator hs0
  obtain ⟨q,hq,hq'⟩ := hgs
  refine ⟨L,u,hL,hl,hu,⟨q,hq,?_⟩,?_⟩
  · rw [←Ideal.mem_span_singleton,←contractPrimitive hu,Ideal.mem_comap,←hg']
    exact hq'
  · exact transferPower (L:=L) (I:=I) heq hg' hu

end F559Curve

end


noncomputable section
namespace F559Curve
open Polynomial F559Profile F559Half F559Half.COverlap F559Half.CLocalTwo F513Half.Ideals Ideals F537Curve.Ideals
open F559Half.LocalTwo (B up down upP M downKer upInj)
local instance : IsDomain A := rationalDomain
local instance : CharZero B := baseZero

theorem vFive : padicValRat 2 (5:ℚ) = 0 := by
  rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
  rfl

theorem vTwo : padicValRat 2 (2:ℚ) = 1 := by
  simpa using padicValRat.self (p := 2) (by decide)

theorem vUp (a : B) : 0 ≤ padicValRat 2 (up a) ∧ (down a ≠ 0 → padicValRat 2 (up a) = 0) := by
  obtain ⟨m,s,rfl⟩ := IsLocalization.exists_mk'_eq M a
  have he := IsLocalization.mk'_spec B m s
  have hv (z : ℤ) (hz : (z : ZMod 2) ≠ 0) : padicValRat 2 (z:ℚ) = 0 := by
    rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mpr hz),Nat.cast_zero]
  have hs : (s.val:ZMod 2) ≠ 0 := s.prop
  have hs' : (s.val:ℚ) ≠ 0 := by
    intro e
    exact hs (by rw [Int.cast_eq_zero.mp e,Int.cast_zero])
  let a := IsLocalization.mk' B m s
  rw [show algebraMap ℤ B = Int.castRingHom B from Subsingleton.elim _ _] at he
  change a * (s.val:B) = (m:B) at he
  have hu := congrArg up he
  rw [map_mul,map_intCast,map_intCast] at hu
  by_cases ha : up a = 0
  · change 0 ≤ padicValRat 2 (up a) ∧ (down a ≠ 0 → padicValRat 2 (up a) = 0)
    simp [ha]
  have hh := congrArg (padicValRat 2) hu
  rw [padicValRat.mul ha hs',hv _ hs,add_zero] at hh
  change 0 ≤ padicValRat 2 (up a) ∧ (down a ≠ 0 → padicValRat 2 (up a) = 0)
  rw [hh]
  constructor
  · rw [padicValRat.of_int];simp
  · intro h
    apply hv
    have hd := congrArg down he
    rw [map_mul,map_intCast,map_intCast] at hd
    rw [←hd];exact mul_ne_zero h hs

theorem vOdd {a : B} (h : down a ≠ 0) :
    up a ≠ 0 ∧ padicValRat 2 (up a) = 0 := by
  refine ⟨?_,(vUp a).2 h⟩
  intro e
  exact h (by rw [upInj (e.trans (map_zero up).symm),map_zero])

theorem fromVal {x : ℚ} (h : 0 ≤ padicValRat 2 x) : ∃ a : B, up a=x := by
  rcases CPole.unit_or_den x with ha|⟨n,hn,a,ha,he⟩
  · exact ha
  obtain ⟨ha',hv⟩ := vOdd ha
  have hx : x ≠ 0 := by rintro rfl;exact ha' (he.symm.trans (zero_mul _))
  rw [←he,padicValRat.mul hx (by positivity),padicValRat.pow,vTwo] at hv
  omega

theorem vLayer {a e : B} {n : ℕ} (he : down e ≠ 0) (ha : a=2^n*e) :
    padicValRat 2 (up a) = n := by
  obtain ⟨h0,hv⟩ := vOdd he
  rw [ha,map_mul,map_pow,map_ofNat,padicValRat.mul (by positivity) h0,hv,
    padicValRat.pow,vTwo,mul_one,add_zero]

theorem barPoint (x y : ℚ) : bar (pt x y) = pt x (-y) := by
  have h : conjugate f (linear f (5^30*y/2)) = -linear f (5^30*(-y)/2) := by
    change star (linear f _) = _
    unfold linear
    rw [QuadraticAlgebra.star_mk]
    simp [neg_div]
  unfold bar pt pointIdeal
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,h,
    show conjugate f (embed f (X-C (5*x))) = embed f (X-C (5*x)) from (conjugate f).commutes _,
    Ideal.span_insert,Ideal.span_insert (embed f (X-C (5*x))) {linear f (5^30*(-y)/2)},
    Ideal.span_singleton_neg]

theorem onModel {x y : ℚ} (h : 5*y^2 = 4*x^59+1) :
    ((5^30*y-5^29)/2)^2+186264514923095703125*((5^30*y-5^29)/2)=(5*x)^59+5^58 := by
  linear_combination (5^59/4)*h

theorem finiteChart {x y u : B} {k : ℕ} (he : y^2+186264514923095703125*y=x^59+5^58)
    (hz : down y=0) (hk : 0<k) (hx : x = 5 + 2^k*u) (hu : down u ≠ 0) :
    Origin (finiteI x y * pointP.map (conjugate c13f))
      ((X-C x)*(X-C 5)) (affine (X-C 5)) k 2 1 := by
  have hp : Pinned (finiteI x y) (X-C x) := pin_pair (finiteDiv he)
  have hct : ∀ a : B, ((X-C a)*(X-C (5:B))).natDegree=2 := by
    intro a
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
      natDegree_X_sub_C,natDegree_X_sub_C]
  have hnorm : (affine (X-C 5)).norm = (X-C 5)*(X-C 5) := by
    rw [QuadraticAlgebra.norm_def]
    change (X-C 5)*(X-C 5)+(-186264514923095703125)*(X-C 5)*0-(X^59+5^58)*0*0 = (_:B[X])
    ring
  have hm : (affine (X-C 5)).norm.coeff 2=1 := by
    rw [hnorm,←hct 5,coeff_natDegree]
    exact ((monic_X_sub_C _).mul (monic_X_sub_C _)).leadingCoeff
  refine ⟨hk,Or.inl rfl,(monic_X_sub_C _).mul (monic_X_sub_C _),hct _,hp.mul pinP.conj,
    finite_near he hz hx,by rw [hnorm,hct],by rw [hm];exact isUnit_one,?_,
    fun _ => ⟨rfl,hnorm,by simp⟩⟩
  rw [hm,map_one,one_mul,hnorm]
  have hq : Perturb down k 1 1 (X-C x) (X-C 5) := by
    refine ⟨C (-u),?_,?_,?_⟩
    · rw [hx,map_add,map_mul,map_pow,map_ofNat (C : B →+* B[X]) 2,map_neg];ring
    · rw [map_C,map_neg];exact C_ne_zero.mpr (neg_ne_zero.mpr hu)
    · rw [map_C,natDegree_C]
  exact hq.mul_right (m:=1) (by
    unfold Full
    rw [Polynomial.map_sub,map_X,map_C]
    exact ⟨(monic_X_sub_C _).ne_zero,natDegree_X_sub_C _⟩)

theorem finiteStart {x y : ℚ} {k : ℕ} (h : 5*y^2 = 4*x^59+1) (hx : x ≠ 1)
    (hk : 0 < k) (hv : padicValRat 2 (x-1) = k) (hy : ‖((y-1:ℚ):Padic 2)‖ ≤ (1:ℝ)/4) :
    ∃ p H, Origin (pt x y * pt 1 (-1)) p H k 2 1 := by
  obtain ⟨r,hr⟩ := fromVal (x:=x-1) (by omega)
  let a := 5*(r+1)
  have ha : up a = 5*x := by unfold a;rw [map_mul,map_add,map_ofNat,map_one,hr];ring
  obtain ⟨b,hb,he⟩ := integral_y (x:=a) (by rw [ha];exact onModel h)
  have hz : down b = 0 := by
    by_contra hn
    obtain ⟨hb0,hv'⟩ := vOdd hn
    have hn' : ‖((up b:ℚ):Padic 2)‖ = 1 := by
      rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hb0),Padic.valuation_ratCast,hv']
      simp
    have ht : ‖(2:Padic 2)‖ = (1:ℝ)/2 := by simpa [one_div] using Padic.norm_p (p:=2)
    have hf : ‖(5:Padic 2)‖ = 1 := by
      simpa using (Padic.norm_natCast_eq_one_iff (p:=2) (n:=5)).mpr (by decide)
    have hb' : 2*up b = 5^30*(y-1)+4*5^29 := by rw [hb];ring
    have eq := congrArg (fun z : ℚ => ‖(z:Padic 2)‖) hb'
    push_cast at eq hy
    have ht' := Padic.nonarchimedean (5^30*((y:Padic 2)-1)) (4*5^29)
    rw [←eq,norm_mul,ht,hn',norm_mul,norm_pow,hf,one_pow,one_mul,
      norm_mul,norm_pow,hf,one_pow,mul_one,show (4:Padic 2)=2^2 by norm_num,norm_pow,ht] at ht'
    rcases le_max_iff.mp ht' with h|h <;> linarith
  have ha5 : a ≠ 5 := by intro e; rw [e,map_ofNat] at ha;exact hx (by linarith)
  obtain ⟨m,u,hm,hm',hu⟩ := dyadic_finite he ha5
  have hmk := vLayer (a:=a-5) hu (by rw [hm',add_sub_cancel_left])
  rw [map_sub,ha,map_ofNat,show 5*x-5=5*(x-1) by ring,
    padicValRat.mul (by norm_num) (sub_ne_zero.mpr hx),vFive,hv,zero_add] at hmk
  have hm'' : k = m := by omega
  subst m
  have e1 : finiteI a b = pt x y := by
    unfold finiteI pt
    rw [show upP (X-C a) = X-C (5*x) by
      change (X-C a : B[X]).map up=_
      rw [Polynomial.map_sub,map_X,map_C,ha],hb,
      show (5^30*y-5^29)/2+186264514923095703125/2 = 5^30*y/2 by ring]
    rfl
  have e2 : pointP = pt 1 1 := by unfold pointP pt;norm_num;rfl
  rw [←barPoint,←e1,←e2]
  exact ⟨_,_,finiteChart he hz hk hm' hu⟩

theorem productPrincipal {I J : Ideal A} {s : A} (hs : s ≠ 0)
    (hi : I ≤ Ideal.span {s}) (hj : J ≤ Ideal.span {star s})
    (h : s * star s ∈ I*J) : I = Ideal.span {s} := by
  refine le_antisymm hi ?_
  rw [Ideal.span_singleton_le_iff_mem]
  have hm := Ideal.mul_mono (le_refl I) hj h
  rw [mul_comm I,mul_comm s] at hm
  obtain ⟨b,hb,he⟩ := Ideal.mem_span_singleton_mul.mp hm
  have he' : b = s := mul_left_cancel₀ (star_ne_zero.mpr hs) he
  exact he' ▸ hb

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem poleRelation {x y : ℚ} {p : B[X]} {l t c : B} (hx : (5*x)*up t=1)
    (hy : (5^30*y-5^29)/2=up l*(5*x)^30) (hc : IsUnit c)
    (hp : (1-C t*X)*p=C c*(X^59+5^58-186264514923095703125*C l*X^30-(C l)^2*X^60)) :
    Same (pt x y * pairIdeal f (upP p) (CPole.v l)) 1 := by
  let u := X-C (5*x)
  let v := CPole.v l
  let s := sectionY f v
  have hs : s ≠ 0 := fun h => one_ne_zero
    (show (1:ℚ[X]) = 0 from congrArg QuadraticAlgebra.im h)
  have hnorm : s*star s = embed f (v^2-f) := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    apply congrArg (embed f)
    rw [QuadraticAlgebra.norm_def]
    change (-v)*(-v)+0*(-v)*1-f*1*1=v^2-f
    ring
  have hv : u ∣ v-C (5^30*y/2) := by
    rw [dvd_iff_isRoot,IsRoot.def]
    unfold v CPole.v
    rw [map_mul,map_pow,show upP X=X from map_X _,show upP (C l)=C (up l) from map_C _,
      eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_C,eval_C]
    linear_combination -hy
  have hpt : pt x y = Ideal.span {embed f u,s} := by
    obtain ⟨d,hd⟩ := hv
    have hlin : linear f (5^30*y/2) = s + embed f d * embed f u := by
      rw [←map_mul]
      apply QuadraticAlgebra.ext
      · change -C _ = -v + d*u
        linear_combination hd
      · change (1:ℚ[X]) = 1+0;ring
    unfold pt pointIdeal
    rw [hlin]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro a (rfl|ha)
      · exact Ideal.subset_span (by simp [u])
      rw [Set.mem_singleton_iff] at ha
      rw [ha]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      rintro a (rfl|ha)
      · exact Ideal.subset_span (by simp [u])
      rw [Set.mem_singleton_iff] at ha
      rw [ha]
      exact Ideal.mem_span_pair.mpr ⟨-embed f d,1,by unfold u;ring⟩
  have he := congrArg upP hp
  simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,map_one,
    show upP X=X from map_X _,show upP (C l)=C (up l) from map_C _,
    show upP (C t)=C (up t) from map_C _] at he
  rw [←CPole.model_identity] at he
  have ht : up t ≠ 0 := right_ne_zero_of_mul (hx.symm ▸ one_ne_zero)
  have hq : C (up t) * (u * upP p) = upP (C c) * (v^2-f) := by
    have hh := congrArg (C : ℚ →+* ℚ[X]) hx
    rw [map_mul,map_one] at hh
    unfold u v f
    unfold CPole.model at he
    linear_combination -he - upP p * hh
  have hd : u * upP p ∣ v^2-f := by
    apply ((hc.map C).map upP).dvd_mul_left.mp
    rw [←hq];exact dvd_mul_left _ _
  have hd' : v^2-f ∣ u * upP p := by
    apply ((isUnit_iff_ne_zero.mpr ht).map C).dvd_mul_left.mp
    rw [hq];exact dvd_mul_left _ _
  let J := pt x y * pairIdeal f (upP p) (CPole.v l)
  have hj : J ≤ Ideal.span {s} := by
    unfold J
    rw [hpt]
    change Ideal.span {embed f u,s} * Ideal.span {embed f (upP p),s} ≤ _
    rw [Ideal.span_pair_mul_span_pair,Ideal.span_le]
    intro a ha
    rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · rw [←map_mul]
      exact dvd_trans (show s ∣ embed f (v^2-f) by rw [←hnorm];exact dvd_mul_right _ _)
        (map_dvd _ hd')
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
  have hb : bar J ≤ Ideal.span {star s} := by
    have h := Ideal.map_mono (f:=conjugate f) hj
    rw [Ideal.map_span,Set.image_singleton] at h
    exact h
  have hint : s*star s ∈ J*bar J := by
    have h' : embed f (u*upP p) ∈ J*bar J := by
      unfold bar J
      rw [Ideal.map_mul,mul_mul_mul_comm,map_mul]
      apply Ideal.mul_mem_mul
      · rw [hpt]
        change embed f u ∈ pairIdeal f u v * Ideal.map (conjugate f) (pairIdeal f u v)
        rw [F559Half.Ideals.pair_conj (f:=f) sep11
          (dvd_sub_comm.mp (dvd_trans (dvd_mul_right _ _) hd))]
        exact Ideal.subset_span (by simp)
      · change embed f (upP p) ∈ pairIdeal f (upP p) v * Ideal.map (conjugate f) (pairIdeal f (upP p) v)
        rw [F559Half.Ideals.pair_conj (f:=f) sep11
          (dvd_sub_comm.mp (dvd_trans (dvd_mul_left _ _) hd))]
        exact Ideal.subset_span (by simp)
    rw [hnorm]
    exact (J*bar J).mem_of_dvd (map_dvd (embed f) hd) h'
  change Same J 1
  rw [productPrincipal hs hj hb hint]
  exact Same.principal hs

set_option maxHeartbeats 1200000 in
theorem poleStart {x y : ℚ} {k : ℕ} (h : 5*y^2 = 4*x^59+1) (hk : 0 < k)
    (hv : padicValRat 2 x = -(2*(k:ℤ))) :
    ∃ I : Ideal A, ∃ p H, Origin I p H k 59 29 ∧ Same (pt x y * (I : Ideal A)) 1 := by
  have hx : x ≠ 0 := by intro e;rw [e,padicValRat.zero] at hv;omega
  have hv5 : padicValRat 2 (5*x) = -(2*(k:ℤ)) := by
    rw [padicValRat.mul (by norm_num) hx,vFive,hv,zero_add]
  have hneg : ¬∃ a : B, up a=5*x := by
    rintro ⟨a,ha⟩
    have h0 := (vUp a).1
    rw [ha,hv5] at h0
    omega
  obtain ⟨t,l,w,ht,htx,hyl,he,_,hw,htw,m,hm,e,he0,hl⟩ :=
    CPole.pole_parameters hneg (onModel h)
  have ht0 : up t ≠ 0 := by intro hz;rw [hz,mul_zero] at htx;exact zero_ne_one htx
  have hv' := congrArg (padicValRat 2) htx
  rw [padicValRat.mul (mul_ne_zero (by norm_num) hx) ht0,hv5,padicValRat.one] at hv'
  let r := 1+5^58*t^59-186264514923095703125*t^29*l
  have hr : down r ≠ 0 := by
    simp [r,ht]
  have hh : l^2=t*r := by unfold r;linear_combination he
  have hh' := congrArg (fun a => padicValRat 2 (up a)) hh
  obtain ⟨hr0,hrv⟩ := vOdd hr
  change padicValRat 2 (up (l^2)) = padicValRat 2 (up (t*r)) at hh'
  rw [map_pow,map_mul,padicValRat.mul ht0 hr0,hrv,padicValRat.pow,vLayer he0 hl] at hh'
  have hmk : m=k := by omega
  subst m
  obtain ⟨c,hc,hmon,hd,hg⟩ := CPole.normal ht hw he0 hl
  let p := C c * CPole.raw t l w
  have hp : (1-C t*X)*p = C c * (X^59+5^58-186264514923095703125*C l*X^30-(C l)^2*X^60) := by
    unfold p
    rw [mul_left_comm,CPole.cover htw he]
  have hdiv := CPole.model_dvd hc hp
  have hnear : z + 2^k * affine (-(C e*X^30)) ∈ (CPole.I p l).comap inc := by
    rw [←CPole.H_close hl];exact CPole.H_mem _ _
  refine ⟨CPole.I p l,p,z,?_,poleRelation htx hyl hc hp⟩
  have hn : z.norm = -CPole.base := by
    rw [QuadraticAlgebra.norm_def]
    change 0*0+(-186264514923095703125)*0*1-(X^59+5^58)*1*1 = -(X^59+5^58:B[X])
    ring
  have hc : z.norm.coeff 59 = -1 := by rw [hn,coeff_neg,CPole.base_coeff]
  refine ⟨hk,Or.inr rfl,hmon,hd,pin_pair hdiv,
    ⟨_,hnear,-affine (-(C e*X^30)),by ring⟩,?_,?_,?_,by intro hbad; omega⟩
  · rw [hn,natDegree_neg,CPole.base,←map_ofNat (C : B →+* B[X]) 5,←map_pow,
      natDegree_X_pow_add_C]
  · rw [hc];exact isUnit_one.neg
  · have ne : C (-1:B)*p = -p := by rw [map_neg,map_one];ring
    rw [hc,ne,hn]
    obtain ⟨E,he,hE,hD⟩ := hg
    refine ⟨-E,by unfold p; rw [he];ring,?_,?_⟩
    · rw [Polynomial.map_neg];exact neg_ne_zero.mpr hE
    · rw [Polynomial.map_neg,natDegree_neg,hD]

end F559Curve

end


/- Degree 59 adaptation of kkkkkkyle's A113–115, FWindow, FColor, FMatch
and FFinite, using the full eighteen coefficients. -/

section
noncomputable section
namespace F559Half.COverlap
open Polynomial GoodTwo F559Profile
open LocalTwo (B down)

def Lo (n : ℕ) (p : K[X]) := p.degree < (n : WithBot ℕ)

variable {n m k : ℕ} {a b c t w : K[X]}

theorem Lo.add (ha : Lo n a) (hb : Lo n b) : Lo n (a+b) :=
  degree_add_le _ _ |>.trans_lt (max_lt ha hb)

theorem Lo.sub (ha : Lo n a) (hb : Lo n b) : Lo n (a-b) :=
  degree_sub_le _ _ |>.trans_lt (max_lt ha hb)

theorem Lo.mul (ha : Lo n a) (hb : b.natDegree ≤ m) : Lo (n+m) (a*b) := by
  unfold Lo
  rw [degree_mul,Nat.cast_add]
  exact lt_of_le_of_lt (add_le_add_right (degree_le_of_natDegree_le hb) _)
    (WithBot.add_lt_add_right (by simp) ha)

theorem Lo.shift (ha : Lo (n+29) (a*X^29)) : Lo n a := by
  rw [Lo,degree_lt_iff_coeff_zero] at ha ⊢
  intro i hi
  rw [←coeff_mul_X_pow a 29 i]
  exact ha _ (by omega)

theorem Lo.sq (ha : Lo n a) : Lo (n+n) (a^2) := by
  by_cases hz : a=0
  · simp [hz,Lo]
  rw [pow_two]
  exact ha.mul ((natDegree_lt_iff_degree_lt hz).mpr ha).le

theorem square_slice (ha : a.natDegree = n) (he : Lo n (b*X^29-a*t))
    (ht : Lo 29 (t*X^29+t^2-w*X^29)) : Lo (n*2) ((a*b+b^2)*X^29-a^2*w) := by
  have hs := (he.mul ha.le).mul (show (X^29:K[X]).natDegree ≤ 29 by rw [natDegree_X_pow])
  have hh := (hs.add (he.sq.mul (show (1:K[X]).natDegree ≤ 29 by simp))).add
    (show Lo (n+n+29) ((t*X^29+t^2-w*X^29)*a^2) by
      rw [add_comm (n+n)]
      exact ht.mul (by rw [natDegree_pow,ha,two_mul]))
  rw [mul_one,show (b*X^29-a*t)^2=(b*X^29)^2-(a*t)^2 by rw [CharTwo.sub_eq_add,CharTwo.add_sq,CharTwo.sub_eq_add]] at hh
  apply Lo.shift
  rw [mul_two]
  convert hh using 1
  ring

def Window (k n : ℕ) (f g : B[X]) (t : K[X]) : Prop :=
  ∃ E : B[X], f=g+2^k*E ∧ Lo n (E.map down*X^29-g.map down*t)

variable {f g p : B[X]}

theorem Window.mul_left (h : Window k n f g t) (hp : Full down m p) :
    Window k (m+n) (p*f) (p*g) t := by
  obtain ⟨E,he,ht⟩ := h
  refine ⟨p*E,by rw [he];ring,?_⟩
  rw [Polynomial.map_mul,Polynomial.map_mul,add_comm m n]
  convert ht.mul hp.2.le using 1
  ring

theorem Window.odd (h : Window k n f g t) (hg : Full down n g)
    (hk : 0 < k) {r : ℕ} (hr : Odd r) : Window k (n*r) (f^r) (g^r) t := by
  obtain ⟨E,he,ht⟩ := h
  have hfg : f.map down=g.map down := by
    rw [he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,
      two_poly (by decide : (2:K)=0),zero_pow hk.ne',zero_mul,add_zero]
  let T := ∑ j ∈ Finset.range r, f^j*g^(r-1-j)
  have hm : T.map down = (g.map down)^(r-1) := by
    change mapRingHom down (∑ j ∈ Finset.range r, f^j*g^(r-1-j)) = _
    rw [map_sum]
    simp only [map_mul,map_pow,show mapRingHom down f = f.map down from rfl,
      show mapRingHom down g = g.map down from rfl,hfg]
    rw [geom_sum₂_self]
    obtain ⟨s,rfl⟩ := hr
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two_poly (by decide : (2:K)=0),
      zero_mul,zero_add,Nat.cast_one,one_mul]
  refine ⟨E*T,?_,?_⟩
  · rw [← sub_eq_iff_eq_add',← mul_assoc,← sub_eq_iff_eq_add'.mpr he]
    exact (Commute.all f g).mul_geom_sum₂ r |>.symm
  rw [Polynomial.map_mul,hm,Polynomial.map_pow]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.pos.ne'
  rw [Nat.succ_sub_one,pow_succ (g.map down) s,Nat.mul_succ,add_comm]
  convert ht.mul (m:=n*s) (b:=(g.map down)^s) (by rw [natDegree_pow,hg.2,mul_comm]) using 1
  ring

end F559Half.COverlap
end

section
noncomputable section
namespace F559Half.COverlap
open Polynomial GoodTwo F559Profile
open LocalTwo (B down)

def allBits : K[X] := X^28+X^27+X^26+X^25+X^24+X^23+X^22+X^21+X^20+X^19+X^18+X^17+X^16+X^15+X^14+X^13+X^12+X^11+X^10+X^9+X^8+X^7+X^6+X^5+X^4+X^3+X^2+X+1

variable {n m k : ℕ} {t w : K[X]} {f g p : B[X]}

theorem Window.sqOne (h : Window 1 n f g t) (hg : Full down n g)
    (ht : Lo 29 (t*X^29+t^2-w*X^29)) : Window 2 (n*2) (f^2) (g^2) w := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨g*E+E^2,by rw [he];ring,?_⟩
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow]
  exact square_slice hg.2 hs ht

theorem Window.sqHigh (h : Window (k+2) n f g t) (hg : Full down n g) :
    Window (k+2+1) (n*2) (f^2) (g^2) t := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨g*E+2^(k+1)*E^2,?_,?_⟩
  · rw [he,pow_succ (2:B[X]) (k+2),pow_succ (2:B[X]) (k+1)];ring
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_ofNat,two_poly (by decide : (2:K)=0),zero_pow (Nat.succ_ne_zero _),
    zero_mul,add_zero,Polynomial.map_pow,mul_two]
  convert hs.mul hg.2.le using 1
  ring

theorem Window.high (h : Window 2 n f g t) (hg : Full down n g) (r : ℕ) :
    Window (r+2) (n*2^r) (f^(2^r)) (g^(2^r)) t := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ (2:ℕ),pow_mul,pow_mul,← mul_assoc]
    exact ih.sqHigh (hg.pow _)

theorem Window.rise (h : Window 1 n f g t) (hg : Full down n g)
    (ht : Lo 29 (t*X^29+t^2-w*X^29)) (r : ℕ) :
    Window (r+2) (n*2^(r+1)) (f^(2^(r+1))) (g^(2^(r+1))) w := by
  rw [pow_succ' (2:ℕ),←mul_assoc,pow_mul,pow_mul g]
  exact (h.sqOne hg ht).high (hg.pow _) r

end F559Half.COverlap
end

section
noncomputable section
namespace F559Half.COverlap
open Polynomial GoodTwo F559Profile
open LocalTwo (B down)

variable {n k m : ℕ} {t w : K[X]} {f g p : B[X]}

theorem Window.flip (h : Window k n f g t) (hk : 0 < k) : Window k n g f t := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨-E,by rw [he];ring,?_⟩
  rw [Polynomial.map_neg,he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_ofNat,two_poly (by decide : (2:K)=0),zero_pow hk.ne',zero_mul,add_zero,
    CharTwo.neg_eq]
  exact hs

local instance : CharZero B := baseZero

theorem Window.agree (h : Window k n f g t) (h' : Window k n p g w)
    (hg : Full down n g) (ha : TopAgree k n f p) : t=w := by
  obtain ⟨E,rfl,hE⟩ := h
  obtain ⟨F,rfl,hF⟩ := h'
  have hs : Lo n ((E.map down-F.map down)*X^29) := by
    rw [Lo,degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_mul_X_pow']
    split
    · rw [coeff_sub,sub_eq_zero]
      exact ha.eq_residual (by decide : (2:K)=0) _ (by omega)
    · rfl
  have hh : Lo n (g.map down*(t-w)) := by
    convert hs.sub (hE.sub hF) using 1
    ring
  by_contra hne
  have hd := (natDegree_lt_iff_degree_lt (mul_ne_zero hg.1 (sub_ne_zero.mpr hne))).mpr hh
  rw [natDegree_mul hg.1 (sub_ne_zero.mpr hne),hg.2] at hd
  omega

end F559Half.COverlap
end

section
noncomputable section
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo F559Profile
open LocalTwo (B down)
local instance : CharZero B := baseZero

private theorem linear_at_one {a : K[X]} (ha : a.natDegree=1) (he : a.eval 1 = 0) :
    a=X-1 := by
  have hn := ne_zero_of_natDegree_gt (show 0 < a.natDegree by omega)
  have hu : a.leadingCoeff = 1 := (by decide : ∀ t : K, t≠0 → t=1) _ (leadingCoeff_ne_zero.mpr hn)
  have hd := dvd_iff_isRoot.mpr (show a.IsRoot 1 from he)
  have hm := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C 1) hd
    (show a.natDegree ≤ (X-C 1:K[X]).natDegree by rw [ha,natDegree_X_sub_C])
  rwa [hu,map_one,one_mul] at hm

theorem Origin.bits {I : Ideal Rational} {p : B[X]} {H : Integral} {k d : ℕ}
    (ho : Origin I p H k d 1) :
    Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits := by
  obtain ⟨_,_,_,hd,_,_,hD,_,⟨E,he,hE,hn⟩,hh⟩ := ho
  obtain ⟨rfl,hg,hp⟩ := hh rfl
  have hv : E.eval 5=0 := by
    have h := congrArg (fun a : B[X] => a.eval 5) he
    simp only [eval_mul,eval_add,eval_C,eval_pow,eval_ofNat,hp,hg,eval_sub,eval_X,
      sub_self,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by norm_num))
  have he' : E.map down=X-1 := by
    apply linear_at_one (by omega)
    rw [←show down 5=1 by rw [map_ofNat];decide,eval_map_apply,hv,map_zero]
  rw [hd,←coeff_natDegree,hD]
  refine ⟨E,he,?_⟩
  rw [he',hg,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,map_ofNat,show (5:K)=1 by decide,map_one]
  rw [show (X-1)*X^29-(X-1)*(X-1)*allBits=(X-1:K[X]) by unfold allBits;ring]
  exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)

end F559Half.COverlap
end

section
/- Adapted from Anon16Fermat5p11.Part113 by bangbangcow. -/
section
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo F559Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
abbrev barIntegral : Integral ≃ₐ[B[X]] Integral := QuadraticAlgebra.starAlgEquiv

variable {I L : Ideal Rational} {p q : B[X]} {H u : Integral} {k n d i : ℕ}

theorem Pinned.integral (hi : Pinned I p) (hp : p.Monic) :
    I.comap inc * (I.comap inc).map barIntegral = Ideal.span {affine p} := by
  have hf : (I.comap inc).map barIntegral = (I.map (F513Half.Ideals.conjugate c13f)).comap inc := by
    apply Ideal.ext
    intro a
    rw [Ideal.mem_map_iff_of_surjective _ barIntegral.surjective,Ideal.mem_comap,
      Ideal.mem_map_iff_of_surjective _ (F513Half.Ideals.conjugate c13f).surjective]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨inc t,ht,(incStar t).symm⟩
    · rintro ⟨t,ht,he⟩
      change star t=inc a at he
      refine ⟨star a,?_,star_star a⟩
      rw [Ideal.mem_comap,incStar,←he,star_star]
      exact ht
  have hn : red (affine p) ≠ 0 := by
    rw [affineRed]
    exact (map_ne_zero_iff _ QuadraticAlgebra.algebraMap_injective).mpr (hp.map down).ne_zero
  rw [hf,←contractMul,hi,contractPrimitive hn]

theorem affine_dvd (h : affine p ∣ affine q) : p ∣ q := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z.re,?_⟩
  have hh := congrArg QuadraticAlgebra.re hz
  change q = p*z.re+(X^59+5^58)*0*z.im at hh
  simpa using hh

theorem norm_link (hi : Pinned I p) (hp : p.Monic) (hl : Pinned L q) (hq : q.Monic)
    (hh : (L.comap inc)^n=Ideal.span {u}*(I.comap inc)) :
    u.norm*p = C u.norm.leadingCoeff*q^n := by
  have he : Ideal.span {affine (q^n)} = Ideal.span {affine (u.norm*p)} := by
    rw [map_pow,←Ideal.span_singleton_pow,←hl.integral hq,mul_pow,←Ideal.map_pow,hh,
      Ideal.map_mul,mul_mul_mul_comm,hi.integral hp,Ideal.map_span,Set.image_singleton,
      Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,map_mul]
    have hstar : u * barIntegral u=affine u.norm :=
      (QuadraticAlgebra.algebraMap_norm_eq_mul_star u).symm
    rw [hstar]
  have h1 := affine_dvd (Ideal.span_singleton_le_span_singleton.mp he.le)
  have h2 := affine_dvd (Ideal.span_singleton_le_span_singleton.mp he.ge)
  have h := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (hq.pow n) h2
    (natDegree_le_of_dvd h1 (hq.pow n).ne_zero)
  rw [leadingCoeff_mul,hp.leadingCoeff,mul_one] at h
  exact h

theorem Near.scale {J : Ideal Integral} (h : Near J k H) (u : Integral) :
    Near (Ideal.span {u}*J) k (u*H) := by
  obtain ⟨t,ht,c,hc⟩ := h
  exact ⟨u*t,Ideal.mul_mem_mul (Ideal.subset_span (by simp)) ht,u*c,by rw [hc];ring⟩

theorem Near.rise {J : Ideal Integral} (h : Near J 1 H) (n : ℕ) :
    Near (J^(2^n)) (n+1) (H^(2^n)) := by
  obtain ⟨t,ht,c,hc⟩ := h
  rw [pow_one] at hc
  exact powerApprox _ ht hc n

theorem PerturbFlip {a b : B[X]} (h : Perturb down k d i a b) :
    Perturb down k d i b a := by
  obtain ⟨E,he,hE,hd⟩ := h
  exact ⟨-E,by rw [he];ring,by rw [Polynomial.map_neg];exact neg_ne_zero.mpr hE,
    by rw [Polynomial.map_neg,natDegree_neg,hd]⟩

end
end F559Half.COverlap

end

section
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo F559Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

end
end F559Half.COverlap
end
end

section
namespace F559Half.COverlap
open F559Curve.Ideals (normalPair pairNormalize)
open Polynomial CLocalTwo Ideals F513Half.Ideals F537Curve.Ideals
open LocalTwo (B down up upP upInj)
noncomputable section
local instance : CharZero B := baseZero

theorem lift_monic {p : B[X]} {q : ℚ[X]} (hp : p.Monic) (hq : q.Monic)
    (h : q ∣ upP p) : ∃ s : B[X], s.Monic ∧ upP s=q := by
  let _ : Algebra B ℚ := up.toAlgebra
  let _ : FaithfulSMul B ℚ := (faithfulSMul_iff_algebraMap_injective B ℚ).mpr upInj
  let _ : IsFractionRing B ℚ := IsFractionRing.of_field B ℚ (by
    intro z
    obtain ⟨n,b,hb⟩ := LocalTwo.clearQ z
    refine ⟨b,2^n,?_⟩
    change z=up b/up (2^n)
    rw [map_pow,map_ofNat,eq_div_iff (by positivity : (2:ℚ)^n ≠ 0),hb])
  obtain ⟨s,hs⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hp h
  rw [hq.leadingCoeff,map_one,mul_one] at hs
  refine ⟨s,?_,hs⟩
  apply upInj
  rw [map_one,← hq.leadingCoeff,←hs]
  exact (leadingCoeff_map_of_injective upInj _).symm

theorem pin_rational {I : Ideal Rational} {b u v : ℚ[X]} (hu : u ∣ c13f-v^2)
    (hI : I = Ideal.span {embed c13f b} * pairIdeal c13f u v) :
    I*I.map (conjugate c13f)= Ideal.span {embed c13f ((normalize b)^2 * normalize u)} := by
  have HB : Ideal.span {embed c13f b} = Ideal.span {embed c13f (normalize b)} := by
    apply le_antisymm
    · exact Ideal.span_singleton_le_span_singleton.mpr
        (map_dvd _ (normalize_dvd_iff.mpr dvd_rfl))
    · exact Ideal.span_singleton_le_span_singleton.mpr
        (map_dvd _ (dvd_normalize_iff.mpr dvd_rfl))
  have he : conjugate c13f (embed c13f b) = embed c13f b := (conjugate c13f).commutes _
  rw [hI,Ideal.map_mul,mul_mul_mul_comm,Ideal.map_span,Set.image_singleton,he,HB,
    pairNormalize c13f u v,pair_conj sep11 (normalize_dvd_iff.mpr hu),
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,
    map_mul,map_pow,sq]

theorem Good.normal {I : Ideal Rational} (hi : Good I) :
    ∃ (b u v : ℚ[X]) (q : B[X]), b ≠ 0 ∧ u.Monic ∧ u ∣ c13f-v^2 ∧
      I = Ideal.span {embed c13f b} * pairIdeal c13f u v ∧
      q.Monic ∧ Pinned I q ∧ upP q=(normalize b)^2 * u := by
  obtain ⟨b,u,v,hb,hu,hI⟩ := normalPair (f:=c13f) I hi.nonzero
  have ho := pin_rational hu hI
  obtain ⟨p,hp,hpI⟩ := hi
  rw [inc_affine] at hpI
  have H : embed c13f (upP p)*embed c13f (upP p) ∈ I*I.map (conjugate c13f) := by
    have hm := Ideal.mem_map_of_mem (conjugate c13f) hpI
    rw [show conjugate c13f (embed c13f (upP p)) = embed c13f (upP p) from (conjugate c13f).commutes _] at hm
    exact Ideal.mul_mem_mul hpI hm
  rw [ho,Ideal.mem_span_singleton,←map_mul] at H
  have hdiv := reflectDvd c13f _ _ H
  have hu0 : u ≠ 0 := ne_zero_of_dvd_ne_zero (show c13f-v^2 ≠ 0 by
    intro h
    have hh := congrArg natDegree (sub_eq_zero.mp h)
    rw [show c13f.natDegree=59 from natDegree_X_pow_sub_C _,natDegree_pow] at hh
    omega) hu
  have hmu := monic_normalize hu0
  obtain ⟨q,hq,hq'⟩ := lift_monic (hp.mul hp) (((monic_normalize hb).pow 2).mul hmu)
    (by rw [map_mul];exact hdiv)
  refine ⟨b,normalize u,v,q,hb,hmu,normalize_dvd_iff.mpr hu,?_,hq,?_,hq'⟩
  · rw [hI,pairNormalize c13f u v]
  · rw [Pinned,inc_affine,hq',ho]
end
end F559Half.COverlap
end

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part115.
   The degree-59 exceptional gap is tracked through a five-term window. -/

section
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo F559Profile F559BoundedPole
open LocalTwo (B down downP downPKer)
noncomputable section
local instance : CharZero B := baseZero

theorem leading_sign (G : Integral) :
    ∃ a : B, G.norm.leadingCoeff=(-1)^G.norm.natDegree*a^2 := by
  have hN : G.norm=normPoly (X^59+5^58) 186264514923095703125 G.re G.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  have hf : (X^59+5^58 : B[X]).natDegree=59 := by
    rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow,natDegree_X_pow_add_C]
  have hm : (X^59+5^58 : B[X]).Monic := by
    rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow]
    exact monic_X_pow_add_C _ (by decide)
  have hh : (186264514923095703125:B[X]).natDegree ≤ 29 := by
    rw [←map_ofNat (C : B →+* B[X]) 186264514923095703125,natDegree_C];decide
  rw [hN]
  by_cases him : G.im=0
  · refine ⟨G.re.leadingCoeff,?_⟩
    simp [normPoly,him,leadingCoeff_pow,natDegree_pow,pow_mul]
  by_cases hv : G.re=0 ∨ 2*G.re.natDegree < 2*G.im.natDegree+59
  · obtain ⟨hd,hl⟩ := norm_odd hf hm hh him hv
    refine ⟨G.im.leadingCoeff,?_⟩
    rw [hl,hd,pow_add,pow_mul];ring
  push Not at hv
  obtain ⟨hd,hl⟩ := norm_even hf hh hv.1 (b:=G.im) (Or.inr (by omega))
  exact ⟨G.re.leadingCoeff,by rw [hl,hd,pow_mul];ring⟩

structure Ready (L : Ideal Rational) (p : B[X]) (G : Integral) (E : B[X]) : Prop where
  near : Near ((L.comap inc)^exponent) 1 G
  degree : G.norm.natDegree = (p^exponent).natDegree
  unit : IsUnit G.norm.leadingCoeff
  error : C G.norm.leadingCoeff*p^exponent = G.norm+2*E
  height : E.natDegree ≤ (p^exponent).natDegree
  vanish : E.coeff (p^exponent).natDegree=0

theorem Pinned.prepare {L : Ideal Rational} {p : B[X]} (hi : Pinned L p) (hp : p.Monic) :
    ∃ G E, Ready L p G E := by
  obtain ⟨g,hg,hg'⟩ := residuePrincipal L (hi.good hp)
  obtain ⟨G,hG,hD,t,ht,e,he⟩ := first _ _ hg hg'
  have hnear : Near ((L.comap inc)^exponent) 1 G := ⟨t,ht,e,he⟩
  have hr := hnear.fixed (by decide : 0 < 1) (by rw [Ideal.map_pow,hg']) hG hD
  have hmod : downP G.norm=downP (p^exponent) := by
    rw [←redNorm,hr,pin_fiber hi hp hg',map_pow];rfl
  have hdeg : (downP G.norm).natDegree=(p^exponent).natDegree := by
    rw [hmod];exact (hp.pow exponent).natDegree_map down
  have hn : G.norm.natDegree=(p^exponent).natDegree := by
    rw [←hr,redNorm] at hD
    rw [hdeg] at hD
    exact hD.antisymm (by rw [←hdeg];exact natDegree_map_le)
  have hl : down G.norm.leadingCoeff=1 := by
    rw [←coeff_natDegree,hn,←coeff_map]
    change (downP G.norm).coeff _=_
    rw [hmod,←hdeg,hmod,coeff_natDegree]
    exact ((hp.pow exponent).map down).leadingCoeff
  have hu := unitLC (by rw [hl];exact one_ne_zero)
  have hz : downP (C G.norm.leadingCoeff*p^exponent - G.norm)=0 := by
    rw [map_sub,map_mul,show downP (C G.norm.leadingCoeff) = C (down G.norm.leadingCoeff) from
      map_C _,hl,map_one,one_mul,hmod,sub_self]
  obtain ⟨E,hE⟩ := downPKer.mp hz
  have h2 : (2:B[X]) ≠ 0 := by norm_num
  refine ⟨G,E,hnear,hn,hu,by linear_combination hE,?_,?_⟩
  · by_cases hE' : E=0
    · simp [hE']
    have h := natDegree_sub_le (C G.norm.leadingCoeff*p^exponent) G.norm
    rw [hE,natDegree_mul h2 hE',natDegree_C_mul hu.ne_zero,hn,max_self] at h
    exact le_trans (Nat.le_add_left _ _) h
  · have h := congrArg (fun f : B[X] => f.coeff (p^exponent).natDegree) hE
    rw [coeff_sub,coeff_C_mul,(hp.pow _).coeff_natDegree,mul_one,←hn,
      coeff_natDegree,sub_self,←map_ofNat (C:B →+* B[X]) 2,coeff_C_mul,hn] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

end
end F559Half.COverlap
end
end
