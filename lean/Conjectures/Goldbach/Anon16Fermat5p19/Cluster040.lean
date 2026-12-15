import Conjectures.Goldbach.Anon16Fermat5p19.Cluster038
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster029
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

section
noncomputable section
namespace Fermat519.RealNine
open NumberField Polynomial Module

def center : Fin 9 → ℤ := ![18916345,15782810,10938963,4909710,-1651587,-8033908,-13545631,-17589475,-19727226]
def scale : ℤ := 10000000
def Near (i : Fin 9) (x : ℝ) : Prop := |x| ≤ 2 ∧ |(scale:ℝ)*x - center i| ≤ 1

def hh (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: u => c+x*hh x u

def bounds (a b : ℤ) : List ℤ → ℤ × ℤ × ℤ
  | [] => (0,0,1)
  | c :: u =>
    let p := bounds a b u
    (c*(p.2.2*scale)+a*p.1, (2*scale)*p.2.1 + b*|p.1|, p.2.2*scale)

theorem bounds_spec {a b : ℤ} {x : ℝ} (h : |x| ≤ 2) (h' : |(scale:ℝ)*x-a| ≤ b)
    (u : List ℤ) :
    0 < ((bounds a b u).2.2 : ℝ) ∧
    |((bounds a b u).2.2 : ℝ)*hh x u-(bounds a b u).1| ≤ (bounds a b u).2.1 := by
  have hs : (0:ℝ)< scale := by norm_num [scale]
  induction u with
  | nil => norm_num [hh,bounds]
  | cons c u ih =>
    set p := bounds a b u
    obtain ⟨hp,he⟩ := ih
    simp only [bounds,←show p = bounds a b u from rfl,hh]
    push_cast
    refine ⟨mul_pos hp hs,?_⟩
    rw [show (p.2.2:ℝ)*scale*((c:ℝ)+x*hh x u) - (c*(p.2.2*scale)+(a:ℝ)*p.1) =
      (x*scale)*((p.2.2:ℝ)*hh x u-p.1) + (scale*x-a)*p.1 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul x,abs_of_pos hs,abs_mul]
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right h hs.le) he
      (abs_nonneg _) (mul_nonneg (by norm_num) hs.le))
      (mul_le_mul_of_nonneg_right h' (abs_nonneg _))

def checkS (a b : ℤ) (u : List ℤ) (v : Bool) : Bool :=
  let p := bounds a b u
  if v then decide (p.1 + p.2.1 < 0) else decide (p.2.1 < p.1)

def Signed9 (x : ℝ) (v : Bool) : Prop := if v then x < 0 else 0 < x

theorem checkS_sound {a b : ℤ} {x : ℝ} (h : |x| ≤ 2) (h' : |(scale:ℝ)*x-a| ≤ b)
    (u : List ℤ) (v : Bool) (hc : checkS a b u v = true) : Signed9 (hh x u) v := by
  obtain ⟨hp,he⟩ := bounds_spec h h' u
  obtain ⟨hl,hu⟩ := abs_le.mp he
  cases v
  · simp only [checkS, Bool.false_eq_true, if_false, decide_eq_true_eq] at hc
    have hc' : ((bounds a b u).2.1:ℝ) < (bounds a b u).1 := by exact_mod_cast hc
    change 0 < hh x u
    exact pos_of_mul_pos_right (by linarith : 0 < ((bounds a b u).2.2:ℝ) * hh x u) hp.le
  · simp only [checkS,if_true,decide_eq_true_eq] at hc
    have hc' : ((bounds a b u).1:ℝ) + (bounds a b u).2.1 < 0 := by exact_mod_cast hc
    change hh x u < 0
    exact neg_of_mul_neg_right (by linarith : ((bounds a b u).2.2:ℝ) * hh x u < 0) hp.le

def gg : List ℤ := [1,5,-10,-20,15,21,-7,-8,1,1]
theorem gg_eq (x : ℝ) : hh x gg = g x := by norm_num [gg,hh,g]; ring

theorem centers : ∀ i : Fin 9, -2*scale < center i - 1 ∧ center i + 1 < 2*scale :=
  by decide +kernel
theorem separated : ∀ i j : Fin 9, i < j → center j + 1 < center i - 1 :=
  by decide +kernel

theorem endpoint (a : ℤ) (ha : -2*scale < a) (hb : a < 2*scale)
    (v : Bool) (hc : checkS a 0 gg v = true) : Signed9 (g ((a:ℝ)/scale)) v := by
  have hs : (0:ℝ)<scale := by norm_num [scale]
  have h : |(a:ℝ)/scale| ≤ 2 := abs_le.mpr
    ⟨(le_div_iff₀ hs).mpr (by exact_mod_cast ha.le),(div_le_iff₀ hs).mpr (by exact_mod_cast hb.le)⟩
  rw [←gg_eq]
  apply checkS_sound h _ _ _ hc
  rw [mul_div_cancel₀ _ hs.ne',sub_self,abs_zero,Int.cast_zero]

theorem alternating : ∀ i : Fin 9, checkS (center i-1) 0 gg (decide (i.val % 2 = 0)) = true ∧
    checkS (center i+1) 0 gg (!(decide (i.val % 2 = 0))) = true := by decide +kernel

theorem real_root (i : Fin 9) : ∃ x : ℝ, g x = 0 ∧ Near i x := by
  have hs : (0:ℝ)<scale := by norm_num [scale]
  obtain ⟨h1,h2⟩ := centers i
  have hl := endpoint _ h1 (by omega) _ (alternating i).1
  have hr := endpoint _ (by omega) h2 _ (alternating i).2
  have hg : Continuous (g : ℝ → ℝ) := by unfold g; fun_prop
  have hab : (((center i-1:ℤ):ℝ)/scale) ≤ ((center i+1:ℤ):ℝ)/scale :=
    div_le_div_of_nonneg_right (by push_cast; linarith) hs.le
  have hroot : ∃ x ∈ Set.Ioo (((center i-1:ℤ):ℝ)/scale) (((center i+1:ℤ):ℝ)/scale), g x = 0 := by
    cases he : decide (i.val % 2 = 0) <;> rw [he] at hl hr
    · exact intermediate_value_Ioo' hab hg.continuousOn ⟨hr,hl⟩
    · exact intermediate_value_Ioo hab hg.continuousOn ⟨hl,hr⟩
  obtain ⟨x,⟨hx,hy⟩,hz⟩ := hroot
  have ha := (div_lt_iff₀ hs).mp hx
  have hb := (lt_div_iff₀ hs).mp hy
  have hh : (-2:ℝ)*scale < center i - 1 := by exact_mod_cast h1
  have hh' : (center i:ℝ) + 1 < 2*scale := by exact_mod_cast h2
  push_cast at ha hb
  refine ⟨x,hz,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · exact ((mul_lt_mul_iff_of_pos_right hs).mp (hh.trans ha)).le
  · exact ((mul_lt_mul_iff_of_pos_right hs).mp (hb.trans hh')).le
  · linarith
  · linarith
end Fermat519.RealNine
end
end

section
noncomputable section
namespace Fermat519.RealNine
open NumberField Polynomial Module
variable {K : Type*} [Field K] [NumberField K] {t : 𝓞 K}

def signs (P : Fin 9 → K →+* ℝ) (x : K) (i : Fin 9) : Bool := decide (P i x < 0)
def Allowed (s : Fin 9 → Bool) : Prop :=
  s 0 = false ∧ s 1 = s 2 ∧ s 3 = s 4 ∧ s 5 = s 6 ∧ s 7 = s 8

theorem lift_real (hd : finrank ℚ K = 9) (ht : g t = 0) (r : ℝ) (hr : g r = 0) :
    ∃ φ : K →+* ℝ, φ (t:K) = r := by
  have hh : IntermediateField.adjoin ℚ ({(t:K)} : Set K) = ⊤ := by
    rw [Field.primitive_element_iff_minpoly_natDegree_eq,minpoly_g ht,hd]
    unfold g; compute_degree!
  let pb := PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ (t:K)) hh
  have hgen : pb.gen = (t:K) := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have he : aeval r (minpoly ℚ pb.gen) = 0 := by
    rw [hgen,minpoly_g ht]
    simp only [g,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,aeval_X]
    exact hr
  refine ⟨(pb.lift r he).toRingHom,?_⟩
  change pb.lift r he (t:K) = r
  rw [← hgen]
  exact pb.lift_gen _ _

theorem places_exist (hd : finrank ℚ K = 9) (ht : g t = 0) :
    ∃ P : Fin 9 → K →+* ℝ, StrictAnti (fun i => P i (t:K)) ∧
      (∀ i, P i (t:K) < 2) ∧ ∀ i, Near i (P i (t:K)) := by
  choose r hr hn using real_root
  choose P hp using fun i => lift_real hd ht (r i) (hr i)
  have hs : (0:ℝ) < scale := by norm_num [scale]
  refine ⟨P,?_,?_,?_⟩
  · intro i j hij
    simp only [hp]
    have h : (center j:ℝ) + 1 < (center i:ℝ) - 1 := by exact_mod_cast separated i j hij
    apply (mul_lt_mul_iff_of_pos_left hs).mp
    linarith [(abs_le.mp (hn i).2).1,(abs_le.mp (hn j).2).2]
  · intro i
    rw [hp]
    have h : (center i:ℝ) + 1 < 2 * scale := by exact_mod_cast (centers i).2
    apply (mul_lt_mul_iff_of_pos_left hs).mp
    linarith [(abs_le.mp (hn i).2).2]
  · intro i; rw [hp]; exact hn i

theorem signed_e0 {i : Fin 9} {x : ℝ} (h : Near i x) : Signed9 (e0 x) (decide (i = 0)) := by
  have he : e0 x = hh x [2,0,-12,0,19,0,-8,0,1] := by norm_num [hh,e0]; ring
  rw [he]
  exact checkS_sound h.1 (by simpa only [Int.cast_one] using h.2 : |(scale:ℝ)*x-center i| ≤ ((1:ℤ):ℝ))
    _ _ ((by decide +kernel : ∀ i : Fin 9, checkS (center i) 1 [2,0,-12,0,19,0,-8,0,1] (decide (i = 0)) = true) i)

theorem signed_e1 {i : Fin 9} {x : ℝ} (h : Near i x) : Signed9 (e1 x) (decide (i = 1)) := by
  have he : e1 x = hh x [6,0,-5,0,1] := by norm_num [hh,e1]; ring
  rw [he]
  exact checkS_sound h.1 (by simpa only [Int.cast_one] using h.2 : |(scale:ℝ)*x-center i| ≤ ((1:ℤ):ℝ))
    _ _ ((by decide +kernel : ∀ i : Fin 9, checkS (center i) 1 [6,0,-5,0,1] (decide (i = 1)) = true) i)

theorem signed_e2 {i : Fin 9} {x : ℝ} (h : Near i x) : Signed9 (e2 x) (decide (i = 2)) := by
  have he : e2 x = hh x [1,-1,10,-5,-15,5,7,-1,-1] := by norm_num [hh,e2]; ring
  rw [he]
  exact checkS_sound h.1 (by simpa only [Int.cast_one] using h.2 : |(scale:ℝ)*x-center i| ≤ ((1:ℤ):ℝ))
    _ _ ((by decide +kernel : ∀ i : Fin 9, checkS (center i) 1 [1,-1,10,-5,-15,5,7,-1,-1] (decide (i = 2)) = true) i)

theorem signed_e3 {i : Fin 9} {x : ℝ} (h : Near i x) : Signed9 (e3 x) (decide (i = 3)) := by
  have he : e3 x = hh x [0,-1,1] := by norm_num [hh,e3]; ring
  rw [he]
  exact checkS_sound h.1 (by simpa only [Int.cast_one] using h.2 : |(scale:ℝ)*x-center i| ≤ ((1:ℤ):ℝ))
    _ _ ((by decide +kernel : ∀ i : Fin 9, checkS (center i) 1 [0,-1,1] (decide (i = 3)) = true) i)

theorem signed_e4 {i : Fin 9} {x : ℝ} (h : Near i x) : Signed9 (e4 x) (decide (i = 4)) := by
  have he : e4 x = hh x [0,3,9,-1,-6,0,1] := by norm_num [hh,e4]; ring
  rw [he]
  exact checkS_sound h.1 (by simpa only [Int.cast_one] using h.2 : |(scale:ℝ)*x-center i| ≤ ((1:ℤ):ℝ))
    _ _ ((by decide +kernel : ∀ i : Fin 9, checkS (center i) 1 [0,3,9,-1,-6,0,1] (decide (i = 4)) = true) i)

theorem signed_e5 {i : Fin 9} {x : ℝ} (h : Near i x) : Signed9 (e5 x) (decide (i = 5)) := by
  have he : e5 x = hh x [2,12,0,-19,0,8,0,-1] := by norm_num [hh,e5]; ring
  rw [he]
  exact checkS_sound h.1 (by simpa only [Int.cast_one] using h.2 : |(scale:ℝ)*x-center i| ≤ ((1:ℤ):ℝ))
    _ _ ((by decide +kernel : ∀ i : Fin 9, checkS (center i) 1 [2,12,0,-19,0,8,0,-1] (decide (i = 5)) = true) i)

theorem signed_e6 {i : Fin 9} {x : ℝ} (h : Near i x) : Signed9 (e6 x) (decide (i = 6)) := by
  have he : e6 x = hh x [4,-7,-9,14,6,-7,-1,1] := by norm_num [hh,e6]; ring
  rw [he]
  exact checkS_sound h.1 (by simpa only [Int.cast_one] using h.2 : |(scale:ℝ)*x-center i| ≤ ((1:ℤ):ℝ))
    _ _ ((by decide +kernel : ∀ i : Fin 9, checkS (center i) 1 [4,-7,-9,14,6,-7,-1,1] (decide (i = 6)) = true) i)

theorem signed_e7 {i : Fin 9} {x : ℝ} (h : Near i x) : Signed9 (e7 x) (decide (i = 7)) := by
  have he : e7 x = hh x [3,-3,-10,10,15,-6,-7,1,1] := by norm_num [hh,e7]; ring
  rw [he]
  exact checkS_sound h.1 (by simpa only [Int.cast_one] using h.2 : |(scale:ℝ)*x-center i| ≤ ((1:ℤ):ℝ))
    _ _ ((by decide +kernel : ∀ i : Fin 9, checkS (center i) 1 [3,-3,-10,10,15,-6,-7,1,1] (decide (i = 7)) = true) i)

theorem signed_e8 {i : Fin 9} {x : ℝ} (h : Near i x) : Signed9 (e8 x) (decide (i = 8)) := by
  have he : e8 x = hh x [0,-3,16,1,-20,0,8,0,-1] := by norm_num [hh,e8]; ring
  rw [he]
  exact checkS_sound h.1 (by simpa only [Int.cast_one] using h.2 : |(scale:ℝ)*x-center i| ≤ ((1:ℤ):ℝ))
    _ _ ((by decide +kernel : ∀ i : Fin 9, checkS (center i) 1 [0,-3,16,1,-20,0,8,0,-1] (decide (i = 8)) = true) i)

theorem signed_u23 {i : Fin 9} {x : ℝ} (h : Near i x) : Signed9 (u23 x) (decide (i = 1) || decide (i = 2)) := by
  have he : u23 x = hh x [1,6,0,-14,0,7,0,-1] := by norm_num [hh,u23]; ring
  rw [he]
  exact checkS_sound h.1 (by simpa only [Int.cast_one] using h.2 : |(scale:ℝ)*x-center i| ≤ ((1:ℤ):ℝ))
    _ _ ((by decide +kernel : ∀ i : Fin 9, checkS (center i) 1 [1,6,0,-14,0,7,0,-1] (decide (i = 1) || decide (i = 2)) = true) i)

theorem signed_u45 {i : Fin 9} {x : ℝ} (h : Near i x) : Signed9 (u45 x) (decide (i = 3) || decide (i = 4)) := by
  have he : u45 x = hh x [-1,-5,4,5,-1,-1] := by norm_num [hh,u45]; ring
  rw [he]
  exact checkS_sound h.1 (by simpa only [Int.cast_one] using h.2 : |(scale:ℝ)*x-center i| ≤ ((1:ℤ):ℝ))
    _ _ ((by decide +kernel : ∀ i : Fin 9, checkS (center i) 1 [-1,-5,4,5,-1,-1] (decide (i = 3) || decide (i = 4)) = true) i)

theorem signed_u67 {i : Fin 9} {x : ℝ} (h : Near i x) : Signed9 (u67 x) (decide (i = 5) || decide (i = 6)) := by
  have he : u67 x = hh x [0,0,6,9,-5,-6,1,1] := by norm_num [hh,u67]; ring
  rw [he]
  exact checkS_sound h.1 (by simpa only [Int.cast_one] using h.2 : |(scale:ℝ)*x-center i| ≤ ((1:ℤ):ℝ))
    _ _ ((by decide +kernel : ∀ i : Fin 9, checkS (center i) 1 [0,0,6,9,-5,-6,1,1] (decide (i = 5) || decide (i = 6)) = true) i)

theorem signed_u89 {i : Fin 9} {x : ℝ} (h : Near i x) : Signed9 (u89 x) (decide (i = 7) || decide (i = 8)) := by
  have he : u89 x = hh x [3,7,-1,-14,0,7,0,-1] := by norm_num [hh,u89]; ring
  rw [he]
  exact checkS_sound h.1 (by simpa only [Int.cast_one] using h.2 : |(scale:ℝ)*x-center i| ≤ ((1:ℤ):ℝ))
    _ _ ((by decide +kernel : ∀ i : Fin 9, checkS (center i) 1 [3,7,-1,-14,0,7,0,-1] (decide (i = 7) || decide (i = 8)) = true) i)

theorem signed_basis {i : Fin 9} {x : ℝ} (h : Near i x) (j : Fin 9) : Signed9 (basisVal x j) (decide (i=j)) := by
  fin_cases j
  · exact signed_e0 h
  · exact signed_e1 h
  · exact signed_e2 h
  · exact signed_e3 h
  · exact signed_e4 h
  · exact signed_e5 h
  · exact signed_e6 h
  · exact signed_e7 h
  · exact signed_e8 h
end Fermat519.RealNine
end
end

section
noncomputable section
namespace Fermat519.RealNine
open NumberField Polynomial Module
variable {K : Type*} [Field K] [NumberField K] {t : 𝓞 K}

theorem totally_real (hd : finrank ℚ K = 9) (ht : g t = 0) :
    NumberField.InfinitePlace.nrComplexPlaces K = 0 := by
  classical
  obtain ⟨P,ho,_⟩ := places_exist hd ht
  let E : Fin 9 → {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} := fun i =>
    ⟨Complex.ofRealHom.comp (P i),by
      rw [ComplexEmbedding.isReal_iff]
      ext1 x
      change star ((P i x:ℝ):ℂ) = _
      simp⟩
  have hi : Function.Injective E := by
    intro i j h
    apply ho.injective
    have h' := congrArg (fun f : {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} => f.1 (t:K)) h
    exact Complex.ofReal_injective h'
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin,InfinitePlace.card_real_embeddings] at hc
  have hr := InfinitePlace.card_add_two_mul_card_eq_rank K
  omega

theorem basisVal_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) (i : Fin 9) :
    φ (basisVal x i) = basisVal (φ x) i := by
  fin_cases i <;> simp [basisVal,e0,e1,e2,e3,e4,e5,e6,e7,e8,map_ofNat]

theorem cand_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) (i j k l : Bool) :
    φ (cand x i j k l) = cand (φ x) i j k l := by
  simp only [cand,u23,u45,u67,u89,map_add,map_sub,map_mul,map_pow,map_neg,map_one,map_ofNat,apply_ite φ]

theorem cand_unit {R : Type*} [CommRing R] {x : R} (h : g x = 0) (i j k l : Bool) :
    IsUnit (cand x i j k l) := by
  have sel {y : R} (h : IsUnit y) (b : Bool) : IsUnit (if b then y else 1) := by
    cases b; exact isUnit_one; exact h
  exact (((sel (u23_unit h) i).mul (sel (u45_unit h) j)).mul (sel (u67_unit h) k)).mul (sel (u89_unit h) l)

theorem Signed9.times {x y : ℝ} {i j : Bool} (hx : Signed9 x i) (hy : Signed9 y j) :
    Signed9 (x*y) (i ^^ j) := by
  cases i <;> cases j
  · exact mul_pos hx hy
  · exact mul_neg_of_pos_of_neg hx hy
  · exact mul_neg_of_neg_of_pos hx hy
  · exact mul_pos_of_neg_of_neg hx hy

theorem Signed9.sel {x : ℝ} {i : Bool} (h : Signed9 x i) (j : Bool) :
    Signed9 (if j then x else 1) (j && i) := by
  cases j
  · exact zero_lt_one
  · exact h

theorem Signed9.sgn {x : ℝ} {i : Bool} (h : Signed9 x i) : decide (x < 0) = i := by
  cases i
  · exact decide_eq_false (not_lt.mpr (le_of_lt (show 0 < x from h)))
  · exact decide_eq_true (show x < 0 from h)

theorem cand_signed {P : Fin 9 → K →+* ℝ} (hn : ∀ i, Near i (P i (t:K)))
    {s : Fin 9 → Bool} (ha : Allowed s) :
    signs P ((cand t (s 1) (s 3) (s 5) (s 7):𝓞 K):K) = s := by
  funext i
  have hs := ((((signed_u23 (hn i)).sel (s 1)).times ((signed_u45 (hn i)).sel (s 3))).times
      ((signed_u67 (hn i)).sel (s 5))).times ((signed_u89 (hn i)).sel (s 7))
  rw [signs,RingOfIntegers.coe_eq_algebraMap,cand_map,cand_map]
  refine hs.sgn.trans ?_
  obtain ⟨h0,h1,h2,h3,h4⟩ := ha
  fin_cases i <;> simp [h0,h1,h2,h3,h4]

abbrev Bits := Fin 9 → Bool
abbrev U (K : Type*) [Field K] [NumberField K] := (𝓞 K)ˣ

def rep (ht : g t = 0) (s : Bits) : U K :=
  ∏ j : Fin 9, if s j then (basisVal_unit ht j).unit else 1

theorem rep_signed (ht : g t = 0) {P : Fin 9 → K →+* ℝ} (hn : ∀ i, Near i (P i (t:K))) (s : Bits) :
    signs P ((rep ht s : 𝓞 K):K) = s := by
  funext i
  let φ := (P i).comp (algebraMap (𝓞 K) K)
  let h : Fin 9 → U K := fun j => if s j then (basisVal_unit ht j).unit else 1
  have hsg (j : Fin 9) : Signed9 (φ (h j : 𝓞 K)) (s j && decide (i = j)) := by
    have hp := (signed_basis (hn i) j).sel (s j)
    change Signed9 (if s j then basisVal (φ t) j else 1) _ at hp
    unfold h
    split <;> rename_i eq
    · rw [eq,if_pos rfl] at hp
      rw [eq,IsUnit.unit_spec,basisVal_map]
      exact hp
    · simp only [eq, Bool.false_and,Units.val_one,map_one]
      exact zero_lt_one
  have hpos : 0 < ∏ j ∈ Finset.univ.erase i, φ (h j : 𝓞 K) := by
    apply Finset.prod_pos
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1.symm
    have h1 := hsg j
    rw [decide_eq_false hne,Bool.and_false] at h1
    exact h1
  change decide (φ ((∏ j : Fin 9, h j : U K) : 𝓞 K) < 0) = s i
  change decide (φ ((Units.coeHom (𝓞 K)) (∏ j : Fin 9, h j)) < 0) = s i
  rw [map_prod,map_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hi : Signed9 (φ (h i : 𝓞 K)) (s i) := by simpa using hsg i
  exact (hi.times (show Signed9 _ false from hpos)).sgn.trans (Bool.xor_false _)

end Fermat519.RealNine
end
end
