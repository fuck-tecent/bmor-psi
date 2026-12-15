import Conjectures.Goldbach.Anon16Fermat5p37.Part9Comparison

/- Dyadic descent on the monic chart. See Stoll, arXiv 1506.04286,
Lemmas 8.3 and 8.4 and Proposition 8.5, and the integral ideal method
in kkkkkkyle's Anon16Fermat5p13 A088, A111, A112 and A113. -/
noncomputable section
namespace F537Curve
open NumberField IsDedekindDomain F513Half.Ideals
open scoped NumberField
local instance : Fact (Irreducible f) := ⟨irr⟩

def pt (x y : ℚ) := pointIdeal f (5*x) (5^19*y/2)

def origin (x y : ℚ) : Disk → Ideal A
  | .pole => pt x y
  | .pos => pt x y * pt 1 (-1)
  | .neg => pt x y * pt 1 1

def InDisk (x y : ℚ) (k : ℕ) : Disk → Prop
  | .pole => padicValRat 2 x = -(2*(k:ℤ))
  | .pos => padicValRat 2 (x-1) = k ∧ ‖((y-1 : ℚ) : Padic 2)‖ ≤ (1:ℝ)/4
  | .neg => padicValRat 2 (x-1) = k ∧ ‖((y+1 : ℚ) : Padic 2)‖ ≤ (1:ℝ)/4

structure Start (x y : ℚ) (k : ℕ) (d : Disk) : Prop where
  curve : 5*y^2 = 4*x^37+1
  other : x ≠ 1
  pos : 0 < k
  disk : InDisk x y k d

private theorem finiteDisk {x y : PadicInt 2} (he : 5*y^2 = 4*x^37+1) :
    ‖x-1‖ < 1 ∧ (‖y-1‖ ≤ (1:ℝ)/4 ∨ ‖y+1‖ ≤ (1:ℝ)/4) := by
  let φ : PadicInt 2 →+* ZMod 8 := PadicInt.toZModPow 3
  have hr := congrArg φ he
  rw [map_mul,map_ofNat,map_pow,map_add,map_mul,map_ofNat,map_pow,map_one] at hr
  have htest : ∀ a b : ZMod 8, 5*b^2 = 4*a^37+1 →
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

theorem start_exists {x y : ℚ} (h : 5*y^2 = 4*x^37+1) (hx : x ≠ 1) :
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
    have he : 4*x^37 = -1 := by rw [hz] at h; linarith
    have hx0 : x ≠ 0 := by intro e; norm_num [e] at he
    have hv := congrArg (padicValRat 2) he
    rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hx0),h4,padicValRat.pow,
      padicValRat.neg,padicValRat.one] at hv
    omega
  have hs : 4*x^37+1 ≠ 0 := h ▸ mul_ne_zero (by norm_num) (pow_ne_zero _ hy)
  have hv := congrArg (padicValRat 2) h
  rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hy),h5,padicValRat.pow] at hv
  rcases lt_or_ge (padicValRat 2 x) 0 with ht|ht
  · have hx0 : x ≠ 0 := by intro e; simp [e] at ht
    have he : padicValRat 2 (4*x^37) = 2+37*padicValRat 2 x := by
      rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hx0),h4,padicValRat.pow]; norm_num
    rw [padicValRat.add_eq_of_lt hs (mul_ne_zero (by norm_num) (pow_ne_zero _ hx0))
      one_ne_zero (by rw [he,padicValRat.one];omega),he] at hv
    refine ⟨(-padicValRat 2 x / 2).toNat,.pole,h,hx,by omega,?_⟩
    unfold InDisk
    omega
  · have hu : 0 ≤ padicValRat 2 (4*x^37) := by
      by_cases hx0 : x = 0
      · simp [hx0]
      rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hx0),h4,padicValRat.pow]
      omega
    have hmin := padicValRat.min_le_padicValRat_add (p:=2) hs
    rw [padicValRat.one] at hmin
    let a : PadicInt 2 := ⟨x,by change ‖(x:Padic 2)‖ ≤ 1; rw [Padic.norm_le_one_iff_val_nonneg,Padic.valuation_ratCast];exact ht⟩
    let b : PadicInt 2 := ⟨y,by change ‖(y:Padic 2)‖ ≤ 1; rw [Padic.norm_le_one_iff_val_nonneg,Padic.valuation_ratCast];omega⟩
    have he : 5*b^2 = 4*a^37+1 := by
      apply Subtype.ext
      change (5:Padic 2)*(y:Padic 2)^2 = 4*(x:Padic 2)^37+1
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

theorem curveNormNe {f : ℚ[X]} (hd : f.natDegree=37) {z : Curve f} (hz : z ≠ 0) :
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

theorem curveMulNe {f : ℚ[X]} (hd : f.natDegree=37) {z w : Curve f} (hz : z ≠ 0) (hw : w ≠ 0) :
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
  ⟨linear f (5^19*y/2),Ideal.subset_span (by simp),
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


open F537Half F537Half.COverlap F537Half.CLocalTwo
open F537Half.LocalTwo (B up down upP)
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
  rw [F537Half.Ideals.pair_conj (f:=f) sep11 P.div]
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

end F537Curve
