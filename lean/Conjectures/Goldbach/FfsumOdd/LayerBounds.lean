import Conjectures.Goldbach.FfsumOdd.UniformRows
import Conjectures.Goldbach.FfsumOdd.EdgeLaw
import Conjectures.Goldbach.FfsumOdd.PatternMoments
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve
import Conjectures.Goldbach.FfsumOdd.HalfShift

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFRowFrame in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFLiftFactors

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}


abbrev Kernel := Poly → Poly → ℝ

variable {k t : Kernel}

def lift (y d : ℕ) (k : Kernel) (Z : Poly) : ℝ :=
  ∑ E ∈ (roughBox y d).filter (· ∣ Z), k E (Z /ₘ E)

def Represents (y d : ℕ) (F : Poly) (a : Test Poly) (k : Kernel) : Prop :=
  ∀ Z ∈ modelSet y d, IsCoprime F Z → lift y d k Z = a (factors Z)

def Bounded (y d : ℕ) (k : Kernel) (L : ℝ) : Prop :=
  ∀ E ∈ roughBox y d, ∀ X, E*X ∈ rawSet y d → |k E X| ≤ L

theorem quotient (he : E.Monic) (hd : E ∣ Z) : E * (Z /ₘ E) = Z := by
  obtain ⟨X,rfl⟩ := hd
  rw [mul_divByMonic_cancel_left X he]

theorem pair_grade (he : monicAt v E) (hx : monicAt d (E*X)) :
    v ≤ d ∧ monicAt (d-v) X := by
  have hm := he.1.of_mul_monic_left hx.1
  have hs := hx.2
  rw [natDegree_mul he.1.ne_zero hm.ne_zero,he.2] at hs
  exact ⟨by omega,hm,by omega⟩

theorem lift_le (hk : Bounded y d k L) (hl : 0 ≤ L) (hd : d/(y+1) ≤ Q)
    (hz : Z ∈ rawSet y d) :
    |lift y d k Z| ≤ (2:ℝ)^Q * L := by
  have hm := mem_monics.mp (mem_filter.mp hz).1
  have hc : ((roughBox y d).filter (· ∣ Z)).card ≤ 2^Q := by
    refine (rough_divisors (a := y) hm.1.ne_zero ?_).trans
      (Nat.pow_le_pow_right (by omega) (by rw [hm.2]; exact hd))
    intro E hE
    obtain ⟨hE,he⟩ := mem_filter.mp hE
    exact ⟨(mem_roughBox.mp hE).2.1,he,(mem_roughBox.mp hE).2.2⟩
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => L) ?_).trans ?_)
  · intro E hE
    obtain ⟨hE,he⟩ := mem_filter.mp hE
    exact hk E hE _ (by rw [quotient (mem_roughBox.mp hE).2.1 he];exact hz)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hl

theorem grade_lift (y d : ℕ) (k : Kernel) (g : Poly → ℝ) :
    ∑ Z ∈ rawSet y d, lift y d k Z * g Z =
      ∑ v ∈ range (d+1), ∑ E ∈ rawSet y v, ∑ X ∈ rawSet y (d-v), k E X * g (E*X) := by
  simp only [lift,sum_mul,sum_filter (s := roughBox y d),ite_mul,zero_mul]
  rw [sum_comm,roughBox_grade]
  refine sum_congr rfl fun v hv => sum_congr rfl fun E he => ?_
  rw [← sum_filter]
  obtain ⟨he,hr⟩ := mem_filter.mp he
  have hm : monicAt v E := mem_monics.mp he
  symm
  refine sum_bij' (fun X _ => E*X) (fun Z _ => Z /ₘ E) ?_ ?_ ?_ ?_ ?_
  · intro X hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have hh := monicAt_mul hm (show monicAt (d-v) X from mem_monics.mp hx)
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hv))] at hh
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_monics.mpr hh,rough_mult.mpr ⟨hr,hx'⟩⟩,
      dvd_mul_right E X⟩
  · intro Z hz
    obtain ⟨hz,⟨X,rfl⟩⟩ := mem_filter.mp hz
    rw [mul_divByMonic_cancel_left X hm.1]
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_monics.mpr (pair_grade hm (mem_monics.mp hz)).2,
      (rough_mult.mp hz').2⟩
  · exact fun X _ => mul_divByMonic_cancel_left X hm.1
  · exact fun Z hz => quotient hm.1 (mem_filter.mp hz).2
  · intro X _
    rw [mul_divByMonic_cancel_left X hm.1]

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFLiftFactors

section FFTwisted

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}


def mark (F : Poly) (a : Test Poly) (E : Poly) : ℝ :=
  if (normalizedFactors E).Nodup ∧ IsCoprime E F then sign (factors E) * a (factors E) else 0

def twist (F : Poly) (a : Test Poly) : Kernel := fun E X => mark F a E * μ X

def validSet (y v : ℕ) (F : Poly) :=
  (modelSet y v).filter fun E => IsCoprime E F

theorem mem_valid :
    E ∈ validSet y v F ↔ monicAt v E ∧ rough y E ∧ Squarefree E ∧ IsCoprime E F := by
  rw [validSet,mem_filter,mem_modelSet]
  refine ⟨fun ⟨⟨hm,hd,hr,hs⟩,hc⟩ => ⟨⟨hm,hd⟩,hr,
    (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mpr hs,hc⟩,?_⟩
  exact fun ⟨⟨hm,hd⟩,hr,hs,hc⟩ => ⟨⟨hm,hd,hr,
    (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs⟩,hc⟩

theorem sign_pair (he : E.Monic) (hz : E*X ∈ modelSet y d) :
    sign (factors (E*X)) = sign (factors E)*μ X := by
  have hm := he.of_mul_monic_left (mem_modelSet.mp hz).1
  have hg := mem_pairs.mpr ⟨he,hm,hz⟩
  obtain ⟨_,_,hx,hd⟩ := pair_info hg
  rw [factors_mul he hm,← factors_sign (mem_modelSet.mp hx).2.2.2,sign,sign,sign,
    card_union_of_disjoint hd,pow_add]

theorem signed_lift (hk : ∀ E X : Poly, E.Monic → E*X ∈ modelSet y d → IsCoprime F (E*X) →
      k E X = sign (factors E) * a (factors E) * μ X) :
    Represents y d F (signed a) k := by
  intro Z hz hc
  have hs : (roughBox y d).filter (· ∣ Z) = (marks y d).filter (· ∣ Z) := by
    ext E
    simp only [marks,mem_filter]
    constructor
    · rintro ⟨he,⟨X,rfl⟩⟩
      have hm := (mem_roughBox.mp he).2.1
      have hx := hm.of_mul_monic_left (mem_modelSet.mp hz).1
      have hh := (pair_info (mem_pairs.mpr ⟨hm,hx,hz⟩)).2.1
      exact ⟨⟨he,(mem_modelSet.mp hh).2.2.2⟩,dvd_mul_right E X⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [lift,hs,signed,marks_divisors hz,mul_sum]
  refine sum_congr rfl fun E he => ?_
  obtain ⟨he₁,⟨X,rfl⟩⟩ := mem_filter.mp he
  have hm := (mem_modelSet.mp (mem_marks.mp he₁).2).1
  rw [mul_divByMonic_cancel_left X hm,hk E X hm hz hc,sign_pair hm hz,mul_right_comm]

theorem twist_lift (y d : ℕ) (F : Poly) (a : Test Poly) :
    Represents y d F (signed a) (twist F a) := by
  refine signed_lift fun E X hm hz hc => ?_
  have hx := hm.of_mul_monic_left (mem_modelSet.mp hz).1
  have hh := (pair_info (mem_pairs.mpr ⟨hm,hx,hz⟩)).2.1
  rw [twist,mark,ite_eq_left ⟨(mem_modelSet.mp hh).2.2.2,
    (hc.of_isCoprime_of_dvd_right (dvd_mul_right E X)).symm⟩]

theorem mark_le (ha : ∀ S, |a S| ≤ L) (F E : Poly) : |mark F a E| ≤ L := by
  unfold mark
  split
  · rw [abs_mul,show |sign (factors E)| = 1 by simp [sign,abs_pow],one_mul]
    exact ha _
  · exact (abs_zero.trans_le ((abs_nonneg _).trans (ha ∅)))

theorem twist_bounded (ha : ∀ S, |a S| ≤ L) (y d : ℕ) (F : Poly) :
    Bounded y d (twist F a) L := by
  intro E _ X _
  rw [twist,abs_mul]
  exact (mul_le_mul_of_nonneg_left (mu_le X) (abs_nonneg _)).trans (by rw [mul_one]; exact mark_le ha F E)

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFTwisted

section FFSheets

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

def cell (y v u e h : ℕ) (F : Poly) (k t : Kernel) : ℝ :=
  ∑ E ∈ rawSet y v, ∑ J ∈ rawSet y u, ∑ X ∈ rawSet y e, ∑ Y ∈ rawSet y h,
    if E*X+J*Y=F then k E X * t J Y else 0

def sheet (y d j : ℕ) (F : Poly) (k t : Kernel) : ℝ :=
  ∑ v ∈ range (d+1), ∑ u ∈ range (j+1), cell y v u (d-v) (j-u) F k t

theorem cell_symm (y v u e h : ℕ) (F : Poly) (k t : Kernel) :
    cell y v u e h F k t = cell y u v h e F t k := by
  unfold cell
  rw [sum_comm]
  refine sum_congr rfl fun J _ => sum_congr rfl fun E _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun Y _ => sum_congr rfl fun X _ =>
    by rw [add_comm (E*X), mul_comm (k E X)]

theorem cell_all (y v u e h : ℕ) (F : Poly) (k t : Kernel) :
    cell y v u e h F k t =
    ∑ E ∈ monics v, ∑ J ∈ monics u, ∑ X ∈ monics e, ∑ Y ∈ monics h,
      if E*X+J*Y=F ∧ rough y (E*X) ∧ rough y (J*Y) then k E X * t J Y else 0 := by
  simp only [cell,rawSet,sum_filter,rough_mult]
  simp_rw [ite_sum_zero]
  refine sum_congr rfl fun E _ => sum_congr rfl fun J _ =>
    sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  split_ifs <;> first | rfl | tauto

theorem lift_glue (y d j : ℕ) (F : Poly) (k t : Kernel) :
    (∑ Z ∈ rawPairs y d j F, lift y d k (F-Z) * lift y j t Z) =
      ∑ W ∈ rawSet y d, lift y d k W *
        ∑ Z ∈ rawSet y j, lift y j t Z * (if W+Z=F then 1 else 0) := by
  rw [rawPairs,sum_filter]
  simp only [mul_sum,mul_ite,mul_one,mul_zero,← eq_sub_iff_add_eq]
  rw [sum_comm (s := rawSet y d)]
  refine sum_congr rfl fun Z _ => ?_
  rw [sum_ite_eq']

theorem assemble (y d j : ℕ) (F : Poly) (k t : Kernel) :
    sheet y d j F k t =
    ∑ Z ∈ rawPairs y d j F, lift y d k (F-Z) * lift y j t Z := by
  rw [lift_glue,grade_lift]
  simp_rw [grade_lift,mul_sum,mul_ite,mul_zero,mul_one]
  unfold sheet cell
  refine sum_congr rfl fun v _ => ?_
  simp_rw [sum_comm (s := rawSet y (d-v)) (t := range (j+1))]
  rw [sum_comm (s := rawSet y v) (t := range (j+1))]
  exact sum_congr rfl fun u _ => sum_congr rfl fun E _ =>
    by rw [sum_comm (s := rawSet y u) (t := rawSet y (d-v))]

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFSheets

section FFSampleLift

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}


def discard (n Q y : ℕ) (L M : ℝ) : ℝ :=
  4*(𝓺:ℝ)*(n:ℝ)^2 * ((1+2*(𝓺:ℝ))*(n+1)) * ((2^Q*L)*(2^Q*M)) * tail y

theorem sample_correct (ha : Represents y d F a k) (hb : Represents y j F b t)
    (hz : Z ∈ sampleSet y d j F) :
    lift y d k (F-Z) * lift y j t Z = a (factors (F-Z)) * b (factors Z) := by
  obtain ⟨hz,hw,hc⟩ := mem_filter.mp hz
  have hy : IsCoprime F Z := by
    have hh := endpoint_coprime F (F-Z)
    rw [sub_sub_cancel] at hh
    exact hh.mp hc.symm
  rw [ha _ hw ((endpoint_coprime F Z).mp hc),hb _ hz hy]

theorem sample_error (hh : Adjacent n d j l) (hf : monicAt n F)
    (ha : Represents y d F a k) (hb : Represents y j F b t)
    (hk : Bounded y d k L) (ht : Bounded y j t M)
    (hl : 0 ≤ L) (hm : 0 ≤ M) (hd : d/(y+1) ≤ Q) (hj : j/(y+1) ≤ Q) :
    |sampleValue y n d j F a b - unitWeight n F * sheet y d j F k t| ≤
      discard n Q y L M := by
  have he (Z) (hz : Z ∈ rawPairs y d j F) :
      |lift y d k (F-Z) * lift y j t Z| ≤ (2^Q*L)*(2^Q*M) := by
    rw [abs_mul]
    exact mul_le_mul (lift_le hk hl hd (mem_filter.mp hz).2)
      (lift_le ht hm hj (mem_filter.mp hz).1) (abs_nonneg _) (by positivity)
  have h₁ := (dropped (sample_subset y d j F) he).trans
    (mul_le_mul_of_nonneg_right (hh.sample_bad hf y) (by positivity))
  rw [sum_congr (s₁ := sampleSet y d j F) rfl
    (fun _ hz => sample_correct ha hb hz),← assemble] at h₁
  rw [sampleValue,abs_sub_comm,← mul_sub,abs_mul,abs_of_nonneg (unit_nonneg _ _)]
  refine (mul_le_mul (hh.weight F) h₁ (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold discard
  field_simp

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFSampleLift

section FFEdgeSigns

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {f g : ℝ → ℝ}

def scaleMark (d : ℕ) (f : ℝ → ℝ) : Kernel := fun E X => f (E.natDegree/(d:ℝ)) * μ X

def block (F : Poly) : Kernel := fun _ X => if IsCoprime F X then 0 else 1

def plain : Kernel := fun _ _ => 1

def gate (F : Poly) : Kernel := fun _ X => if IsCoprime F X then μ X else 0

theorem scale_lift (y d : ℕ) (F : Poly) (f : ℝ → ℝ) :
    Represents y d F (signed (scalar (normDeg d) f)) (scaleMark d f) := by
  refine signed_lift fun E X hm hz _ => ?_
  have hx := hm.of_mul_monic_left (mem_modelSet.mp hz).1
  have hh := (pair_info (mem_pairs.mpr ⟨hm,hx,hz⟩)).2.1
  rw [scaleMark,scalar,mass_sample d hh,← mul_assoc,sign_sq,one_mul]

theorem scale_range (hd : v ≤ d) : (v:ℝ)/d ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity)⟩

theorem scale_bounded (hf : ∀ s ∈ Set.Icc (0:ℝ) 1, |f s| ≤ 2) (y d : ℕ) :
    Bounded y d (scaleMark d f) 2 := by
  intro E he X _
  rw [scaleMark,abs_mul]
  exact (mul_le_mul_of_nonneg_left (mu_le X) (abs_nonneg _)).trans (by
    rw [mul_one];exact hf _ (scale_range (mem_roughBox.mp he).1))

theorem bad_lift (y d : ℕ) (F : Poly) :
    Represents y d F 0 (block F) := by
  intro Z _ hc
  apply sum_eq_zero
  intro E he
  obtain ⟨he',⟨X,rfl⟩⟩ := mem_filter.mp he
  rw [block,mul_divByMonic_cancel_left X (mem_roughBox.mp he').2.1,
    ite_eq_left (hc.of_isCoprime_of_dvd_right (dvd_mul_left X E))]

theorem plain_lift (y d : ℕ) (F : Poly) :
    Represents y d F (unsigned fun _ => 1) plain := by
  intro Z hz _
  rw [marks_divisors hz,lift]
  refine sum_congr ?_ fun _ _ => rfl
  ext E
  simp only [marks,mem_filter]
  constructor
  · rintro ⟨he,⟨X,rfl⟩⟩
    have hm := (mem_roughBox.mp he).2.1
    have hx := hm.of_mul_monic_left (mem_modelSet.mp hz).1
    have hh := (pair_info (mem_pairs.mpr ⟨hm,hx,hz⟩)).2.1
    exact ⟨⟨he,(mem_modelSet.mp hh).2.2.2⟩,dvd_mul_right E X⟩
  · exact fun h => ⟨h.1.1,h.2⟩

theorem bad_nonneg (F E X : Poly) : 0 ≤ block F E X := by
  unfold block
  split <;> norm_num

theorem block_total (hh : Adjacent n d j l) (hf : monicAt n F) (hq : 0 < Q) :
    unitWeight n F * sheet (n/Q) d j F (block F) plain ≤ discard n Q (n/Q) 1 1 := by
  have hk : Bounded (n/Q) d (block F) 1 := by
    intro E _ X _
    unfold block
    split <;> norm_num
  have ht : Bounded (n/Q) j plain 1 := by
    intro _ _ _ _
    norm_num [plain]
  have h₁ := sample_error hh hf (bad_lift _ _ _) (plain_lift _ _ _) hk ht
    zero_le_one zero_le_one (factor_capacity hq hh.range.2.1) (factor_capacity hq hh.range.2.2.2.1)
  simp only [sampleValue,Pi.zero_apply,zero_mul,sum_const_zero,mul_zero,zero_sub,abs_neg] at h₁
  exact (le_abs_self _).trans h₁

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFEdgeSigns

section FFEdgeScales

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

open Reciprocal

def Goal (n d j : ℕ) := (d=n ∧ j=n-1) ∨ (d=n-1 ∧ j=n)

theorem reverse (hh : Goal n d j) : Goal n j d :=
  hh.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)

theorem adj (hh : Goal n d j) : ∃ l, Adjacent n d j l :=
  hh.elim (fun h => ⟨0,Or.inl ⟨h.1,h.2,rfl⟩⟩) (fun h => ⟨1,Or.inr ⟨h.1,h.2,rfl⟩⟩)

theorem goal_of (o : Bool) (n : ℕ) : Goal n (leftDegree o n) (rightDegree o n) := by
  cases o <;> simp [Goal,leftDegree,rightDegree]

theorem ratio_range (hn : 2 ≤ n) (hh : Goal n d j) (hv : v ≤ d) :
    (v:ℝ) ≤ (v/(d:ℝ))*n ∧ (v/(d:ℝ))*n ≤ (v:ℝ)+1 := by
  unfold Goal at hh
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0<d by omega)
  have h₀ : (d:ℝ) ≤ n := by exact_mod_cast (show d ≤ n by omega)
  have h₁ : (n:ℝ) ≤ d+1 := by exact_mod_cast (show n ≤ d+1 by omega)
  have h₂ : (v/(d:ℝ))*d = v := div_mul_cancel₀ _ hd.ne'
  obtain ⟨hr,hr'⟩ := scale_range hv
  constructor
  · exact h₂.symm.trans_le (mul_le_mul_of_nonneg_left h₀ hr)
  · exact (mul_le_mul_of_nonneg_left h₁ hr).trans (by rw [mul_add,mul_one,h₂];gcongr)

def EdgeCase (s r : ℝ) : Prop :=
  6 + margin ≤ 8*max s r + 5*min s r ∧
    max s r ≤ 501/1000 ∧ (max s r ≤ 1/2 ∨ 45/100 ≤ min s r)

theorem edge_swap {s r : ℝ} (hp : EdgeCase s r) : EdgeCase r s := by
  unfold EdgeCase
  rw [max_comm r,min_comm r]
  exact hp

theorem edge_scales (hn : 2 ≤ n) (hh : Goal n d j) (hv : v ≤ d) (hu : u ≤ j)
    (hp : EdgeCase (v/(d:ℝ)) (u/(j:ℝ))) (hvu : u/(j:ℝ) ≤ v/(d:ℝ)) :
    (u:ℝ) ≤ v+1 ∧ (6+margin)*n ≤ 8*(v:ℝ)+5*(u:ℝ)+13 ∧
    (v:ℝ) ≤ 501/1000*n ∧ ((v:ℝ) ≤ 1/2*n ∨ 45/100*n ≤ (u:ℝ)+1) := by
  rw [EdgeCase,max_eq_left hvu,min_eq_right hvu] at hp
  obtain ⟨hl,he,hp⟩ := hp
  obtain ⟨hv₀,hv₁⟩ := ratio_range hn hh hv
  obtain ⟨hu₀,hu₁⟩ := ratio_range hn (reverse hh) hu
  have hc := Nat.cast_nonneg (α := ℝ) n
  refine ⟨hu₀.trans ((mul_le_mul_of_nonneg_right hvu hc).trans hv₁),?_,
    hv₀.trans (mul_le_mul_of_nonneg_right he hc),?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hl hc,hv₁,hu₁]
  · exact hp.imp (fun hs => hv₀.trans (mul_le_mul_of_nonneg_right hs hc))
      (fun hs => (mul_le_mul_of_nonneg_right hs hc).trans hu₁)

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFEdgeScales

section FFRowFrame

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

structure Frame (v u e h m : ℕ) : Prop where
  l : u+m ≤ e
  r : v+m ≤ h
  eq : e=u+m ∨ h=v+m

def origin (E J F : Poly) (e h : ℕ) :=
  ((monics e) ×ˢ (monics h)).filter fun p => E*p.1 + J*p.2 = F

theorem mem_origin :
    (P,R) ∈ origin E J F e h ↔ monicAt e P ∧ monicAt h R ∧ E*P+J*R=F := by
  simp only [origin,mem_filter,mem_product,mem_monics,monicAt,and_assoc]

theorem frame_of (hh : Goal n d j) (hn : 1 ≤ n) (he : v+u+m=n-1) :
    Frame v u (d-v) (j-u) m := by
  unfold Goal at hh
  constructor <;> omega

theorem frame_small (hx : x ∈ vectors m) (hj : monicAt u J) (hs : u+m ≤ e) :
    (J*x).degree < e := by
  rw [small_mul_iff hj.1.ne_zero (by rw [hj.2];omega),hj.2]
  exact (mem_vectors.mp hx).trans_le (by exact_mod_cast (show m ≤ e-u by omega))

theorem Frame.param (hs : Frame v u e h m) (he : monicAt v E) (hj : monicAt u J)
    (ho : (P,R) ∈ origin E J F e h) (hx : x ∈ vectors m) :
    (P+J*x,R-E*x) ∈ origin E J F e h := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_origin.mp ho
  refine mem_origin.mpr ⟨monicAt_add h₁ (frame_small hx hj hs.l),?_,?_⟩
  · rw [sub_eq_add_neg]
    exact monicAt_add h₂ (by rw [degree_neg];exact frame_small hx he hs.r)
  · linear_combination h₃

theorem Frame.surj (hs : Frame v u e h m) (he : monicAt v E) (hj : monicAt u J)
    (hc : IsCoprime E J) (ho : (P,R) ∈ origin E J F e h) (hz : (X,Y) ∈ origin E J F e h) :
    ∃ x ∈ vectors m, P+J*x=X ∧ R-E*x=Y := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_origin.mp ho
  obtain ⟨h₄,h₅,h₆⟩ := mem_origin.mp hz
  have ha : E*(X-P) = J*(R-Y) := by linear_combination h₆ - h₃
  obtain ⟨x,hx⟩ : J ∣ X-P := hc.symm.dvd_of_dvd_mul_left (by rw [ha];exact dvd_mul_right _ _)
  have hy : R-Y = E*x := by
    apply mul_left_cancel₀ hj.1.ne_zero
    rw [← ha,hx]
    ring
  refine ⟨x,mem_vectors.mpr ?_,by rw [← hx,add_sub_cancel],by rw [← hy,sub_sub_cancel]⟩
  rcases hs.eq with hl|hr
  · have h₀ := diff_degree h₄ h₁
    rwa [hx,small_mul_iff hj.1.ne_zero (by rw [hj.2];omega),hj.2,hl,Nat.add_sub_cancel_left] at h₀
  · have h₀ := diff_degree h₂ h₅
    rwa [hy,small_mul_iff he.1.ne_zero (by rw [he.2];omega),he.2,hr,Nat.add_sub_cancel_left] at h₀

theorem Frame.fubini (hs : Frame v u e h m) (he : monicAt v E) (hj : monicAt u J)
    (hc : IsCoprime E J) (ho : (P,R) ∈ origin E J F e h) (g : Kernel) :
    ∑ b ∈ origin E J F e h, g b.1 b.2 =
      ∑ x ∈ vectors m, g (P+J*x) (R-E*x) := by
  symm
  refine sum_bij (fun x _ => (P+J*x,R-E*x)) (fun _ hx => hs.param he hj ho hx)
    (fun _ _ _ _ hx => mul_left_cancel₀ hj.1.ne_zero (add_left_cancel (Prod.mk.inj hx).1))
    ?_ (fun _ _ => rfl)
  rintro ⟨X,Y⟩ hz
  obtain ⟨x,hx,h₁,h₂⟩ := hs.surj he hj hc ho hz
  exact ⟨x,hx,Prod.ext h₁ h₂⟩

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFRowFrame

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFCutGrowth in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFStrand

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick


def strand (y e h : ℕ) (F E J : Poly) (W : Poly → ℝ) : ℝ :=
  ∑ b ∈ origin E J F e h, Trunc.pass y F (E*b.1) * (W b.1 * μ b.2)

theorem strand_double (y e h : ℕ) (F E J : Poly) (W : Poly → ℝ) :
    strand y e h F E J W =
      ∑ X ∈ monics e, ∑ Y ∈ monics h,
        if E*X+J*Y=F ∧ rough y (E*X) ∧ rough y (J*Y) then W X * μ Y else 0 := by
  rw [strand,origin,sum_filter,sum_product]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  by_cases he : E*X+J*Y=F
  · simp only [he,ite_true,Trunc.pass,show F-E*X=J*Y by rw [← he,add_sub_cancel_left],
      true_and,ite_mul,one_mul,zero_mul]
  · simp [he]

theorem strand_raw (he : rough y E) (hj : rough y J) (e h : ℕ) (F : Poly) (W : Poly → ℝ) :
    strand y e h F E J W =
      ∑ X ∈ rawSet y e, ∑ Y ∈ rawSet y h, if E*X+J*Y=F then W X * μ Y else 0 := by
  simp only [strand_double,rawSet,sum_filter,ite_sum_zero,rough_mult,he,hj,true_and]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  split_ifs <;> first | rfl | tauto

theorem strand_param (hs : Frame v u e h m) (he : monicAt v E) (hj : monicAt u J)
    (hc : IsCoprime E J) (ho : (P,R) ∈ origin E J F e h) (y : ℕ) (W : Poly → ℝ) :
    strand y e h F E J W =
      ∑ x ∈ vectors m, Trunc.pass y F (E*P+E*J*x) * (W (P+J*x) * μ (R-E*x)) := by
  unfold strand
  rw [hs.fubini he hj hc ho (fun X Y => Trunc.pass y F (E*X)*(W X * μ Y))]
  exact sum_congr rfl fun x _ => by rw [mul_add,← mul_assoc E]

theorem strand_abs (hs : Frame v u e h m) (he : monicAt v E) (hj : monicAt u J)
    (hc : IsCoprime E J) (ho : (P,R) ∈ origin E J F e h) (y : ℕ) (W : Poly → ℝ) :
    |strand y e h F E J W| =
      realRow E J F P R m y (fun X => (W X : ℂ)) 0 := by
  have hz (t : Poly) : Critical.phase 0 t = 1 := Critical.phase_one _ _ rfl
  rw [strand_param hs he hj hc ho]
  simp only [realRow,correlation,rowSign,hz,mul_one]
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFStrand

section FFSeparated

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

def coeff (a : Test Poly) (E : Poly) : ℝ := sign (factors E) * a (factors E)

def sep (F : Poly) (c W : Poly → ℝ) : Kernel := fun E X =>
  (if (normalizedFactors E).Nodup ∧ IsCoprime E F then c E else 0) * W X

theorem twist_sep (F : Poly) (a : Test Poly) : twist F a = sep F (coeff a) μ := rfl

theorem coeff_abs (a : Test Poly) (E : Poly) : |coeff a E| = |a (factors E)| := by
  simp [coeff,sign,abs_mul,abs_pow]

theorem sep_valid (he : E ∈ validSet y v F) (c W : Poly → ℝ) (X : Poly) :
    sep F c W E X = c E * W X :=
  congrArg (· * W X) (ite_eq_left ⟨(mem_modelSet.mp (mem_filter.mp he).1).2.2.2,
    (mem_filter.mp he).2⟩)

theorem sep_zero (he : E ∈ rawSet y v) (hn : E ∉ validSet y v F) (c W : Poly → ℝ) (X : Poly) :
    sep F c W E X = 0 := by
  rw [sep,ite_eq_right (fun h => hn (mem_filter.mpr ⟨mem_filter.mpr ⟨he,h.1⟩,h.2⟩)),zero_mul]

theorem valid_sub (y v : ℕ) (F : Poly) : validSet y v F ⊆ rawSet y v :=
  fun _ he => (mem_filter.mp (mem_filter.mp he).1).1

theorem cell_sum (y v u e h : ℕ) (F : Poly) (c W b₀ : Poly → ℝ) :
    cell y v u e h F (sep F c W) (sep F b₀ μ) =
      ∑ E ∈ validSet y v F, ∑ J ∈ validSet y u F,
        c E * b₀ J * strand y e h F E J W := by
  unfold cell
  rw [← sum_subset (valid_sub y v F) (fun E he hn => by simp [sep_zero he hn])]
  refine sum_congr rfl fun E he => ?_
  rw [← sum_subset (valid_sub y u F) (fun J hj hn => by simp [sep_zero hj hn])]
  refine sum_congr rfl fun J hj => ?_
  rw [strand_raw (mem_valid.mp he).2.1 (mem_valid.mp hj).2.1]
  simp only [mul_sum,mul_ite,mul_zero,sep_valid he,sep_valid hj]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  split <;> ring

def active (y v u e h : ℕ) (F : Poly) :=
  ((validSet y v F) ×ˢ (validSet y u F)).filter fun p =>
    (origin p.1 p.2 F e h).Nonempty

theorem cell_active (y v u e h : ℕ) (F : Poly) (c W b₀ : Poly → ℝ) :
    cell y v u e h F (sep F c W) (sep F b₀ μ) =
      ∑ p ∈ active y v u e h F, c p.1 * b₀ p.2 * strand y e h F p.1 p.2 W := by
  rw [cell_sum,active,sum_filter,sum_product]
  refine sum_congr rfl fun E _ => sum_congr rfl fun J _ => ?_
  simp only
  split
  · rfl
  next hn =>
    rw [strand,not_nonempty_iff_eq_empty.mp hn,sum_empty,mul_zero]

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFSeparated

section FFActiveRows

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}


variable {p : Poly × Poly} {η τ : ℝ}

theorem active_left (hp : p ∈ active y v u e h F) : p.1 ∈ validSet y v F :=
  (mem_product.mp (mem_filter.mp hp).1).1

theorem active_right (hp : p ∈ active y v u e h F) : p.2 ∈ validSet y u F :=
  (mem_product.mp (mem_filter.mp hp).1).2

theorem valid_origin (hp : p ∈ active y v u e h F) :
    ∃ P R : Poly, Valid p.1 p.2 F P R u v e h y := by
  obtain ⟨⟨P,R⟩,ho⟩ := (mem_filter.mp hp).2
  obtain ⟨he,he',hs,hc⟩ := mem_valid.mp (active_left hp)
  obtain ⟨hj,hj',ht,hd⟩ := mem_valid.mp (active_right hp)
  obtain ⟨ha,hb,hh⟩ := mem_origin.mp ho
  refine ⟨P,R,he,hj,ha,hb,hh,hs,ht,he',hj',hc,hd,?_⟩
  obtain ⟨r,s,hr⟩ := hc
  exact ⟨r+s*P,s*R,by rw [← hh] at hr;linear_combination hr⟩

theorem valid_strand {P R : Poly} (hs : Frame v u e h m) (ht : Valid E J F P R u v e h y)
    (W : Poly → ℝ) :
    |strand y e h F E J W| = realRow E J F P R m y (fun X => (W X : ℂ)) 0 :=
  strand_abs hs ht.left ht.right ht.sep (mem_origin.mpr ⟨ht.first,ht.second,ht.eqn⟩) _ _

def totalStrand (y v u e h : ℕ) (F : Poly) (W : Poly → ℝ) : ℝ :=
  ∑ p ∈ active y v u e h F, |strand y e h F p.1 p.2 W|

theorem active_estimate (hs : Frame v u e h m) (hf : monicAt n F)
    (ht : Estimate u v m e h y n η τ) (hw : ∀ X, |W X| ≤ 1) :
    totalStrand y v u e h F W ≤
      (active y v u e h F).card * ((𝓺:ℝ)^m * OddGoldbach.avoid y F * η) + (𝓺:ℝ)^(m+v+u) * τ := by
  have hh (p) (hp : p ∈ active y v u e h F) := valid_origin hp
  choose! P R hr using hh
  have hw' (_ X : Poly) : ‖(W X : ℂ)‖ ≤ 1 := by simpa using hw X
  refine le_trans (le_of_eq ?_) (ht hf.1.ne_zero hf.2 hr (w := fun _ X => (W X:ℂ)) hw' (fun _ => 0))
  exact sum_congr rfl fun p hp => valid_strand hs (hr p hp) W

theorem active_card (y v u e h : ℕ) (F : Poly) :
    (active y v u e h F).card ≤ (rawSet y v).card * (rawSet y u).card := by
  rw [← card_product]
  exact card_le_card fun p hp => mem_product.mpr
    ⟨valid_sub y v F (active_left hp),valid_sub y u F (active_right hp)⟩

theorem cell_abs (hc : ∀ E ∈ validSet y v F, |c E| ≤ L)
    (hb : ∀ J ∈ validSet y u F, |b₀ J| ≤ M) (hl : 0 ≤ L) (W : Poly → ℝ) (e h : ℕ) :
    |cell y v u e h F (sep F c W) (sep F b₀ μ)| ≤
      L*M*totalStrand y v u e h F W := by
  rw [cell_active,totalStrand,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hc _ (active_left hp)) (hb _ (active_right hp)) (abs_nonneg _) hl) (abs_nonneg _)

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFActiveRows

section FFStrandTrivial

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}


def sieveCost : ℝ := 1 + sieveRate 0

theorem sieveCost_pos : 0 < sieveCost := add_pos_of_pos_of_nonneg one_pos (rate_nonneg 0)

theorem strand_major {P R : Poly} (hs : Frame v u e h m)
    (ht : Valid E J F P R u v e h y) (hw : ∀ X, |W X| ≤ 1)
    (hy : 1 ≤ y) (hm : 3+8*y ≤ m) :
    |strand y e h F E J W| ≤ (𝓺:ℝ)^m * OddGoldbach.avoid y F * sieveCost := by
  rw [strand_param hs ht.left ht.right ht.sep (mem_origin.mpr ⟨ht.first,ht.second,ht.eqn⟩)]
  have hq : ∑ x ∈ vectors m, Trunc.pass y F (E*P+E*J*x) =
      ((sifted m y F (E*P) (E*J)).card : ℝ) := by
    simp only [Trunc.pass,sifted,sum_boole]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun x =>
    Trunc.pass y F (E*P+E*J*x)) ?_).trans ?_)
  · intro x _
    rw [abs_mul,abs_mul]
    unfold Trunc.pass
    split
    · rw [abs_one,one_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw _)).trans (mu_le _)
    · rw [abs_zero,zero_mul]
  · rw [hq]
    have hh := (le_abs_self _).trans (sifted_count m y 0 F (E*P) (E*J) hy hm
      (rough_mult.mpr ⟨ht.re,ht.rj⟩))
    rw [sieveCost,sieveRate,mul_add,mul_one,add_comm]
    exact sub_le_iff_le_add.mp hh

theorem active_trivial (hs : Frame v u e h m) (F : Poly) (hw : ∀ X, |W X| ≤ 1)
    (hy : 1 ≤ y) (hm : 3+8*y ≤ m) :
    totalStrand y v u e h F W ≤
      (active y v u e h F).card * ((𝓺:ℝ)^m * OddGoldbach.avoid y F * sieveCost) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨P,R,ht⟩ := valid_origin hp
  exact strand_major hs ht hw hy hm

theorem active_density (hb : 0 ≤ L) (he : m+v+u=n-1) (y e h : ℕ) (F : Poly) :
    (active y v u e h F).card * ((𝓺:ℝ)^m * OddGoldbach.avoid y F * L) ≤
      (𝓺:ℝ)^(n-1) * OddGoldbach.avoid y F * Degree.R y v * Degree.R y u * L := by
  have hp := avoid_positive y F
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (active_card y v u e h F)) (show (0:ℝ) ≤ (𝓺:ℝ)^m * OddGoldbach.avoid y F * L by positivity)).trans_eq ?_
  rw [← he,pow_add,pow_add,Nat.cast_mul]
  unfold Degree.R density rawSet
  field_simp

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFStrandTrivial

section FFCellRows

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

open Reciprocal

theorem target_one (hx : X.Monic) (J Y F : Poly) (v y : ℕ) (r : ℝ) :
    (∑ E ∈ monics v,
      if E*X+J*Y=F ∧ rough y (E*X) ∧ rough y (J*Y) then r else 0) =
    if X ∣ F-J*Y ∧ monicAt v ((F-J*Y) /ₘ X) ∧ rough y (J*Y) ∧ rough y (F-J*Y)
    then r else 0 := by
  have ho {E : Poly} (h : E*X + J*Y = F) :
      X ∣ F-J*Y ∧ (F-J*Y) /ₘ X = E := by
    rw [← h,add_sub_cancel_right,mul_comm E,mul_divByMonic_cancel_left E hx]
    exact ⟨dvd_mul_right X E,rfl⟩
  split
  next ha =>
    obtain ⟨he,hv,hj,hf⟩ := ha
    rw [sum_eq_single_of_mem _ (mem_monics.mpr hv)]
    · have h₁ := (mul_comm _ X).trans (quotient hx he)
      rw [h₁,ite_eq_left ⟨sub_add_cancel _ _,hf,hj⟩]
    · exact fun E _ hh => ite_eq_right fun hu => hh (ho hu.1).2.symm
  next ha =>
    apply sum_eq_zero
    intro E he
    apply ite_eq_right
    rintro ⟨hs,hr,hj⟩
    obtain ⟨h₀,h₁⟩ := ho hs
    apply ha
    refine ⟨h₀,by rw [h₁];exact mem_monics.mp he,hj,?_⟩
    rw [← hs,add_sub_cancel_right]
    exact hr

theorem cell_factor (y v u e h : ℕ) (F : Poly) (p : Poly → ℝ) :
    cell y v u e h F (fun _ X => p X) (fun _ Y => μ Y) =
      ∑ X ∈ monics e, p X * factorRow F X y u v h := by
  rw [cell_all]
  simp_rw [sum_comm (s := monics u) (t := monics e)]
  rw [sum_comm (s := monics v) (t := monics e)]
  refine sum_congr rfl fun X hx => ?_
  rw [sum_comm (s := monics v) (t := monics u),factorRow,mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [sum_comm (s := monics v) (t := monics h),mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  rw [target_one (mem_monics.mp hx).1,mul_ite,mul_zero]

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFCellRows

section FFEdgeCofactor

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

open Reciprocal
variable {f g : ℝ → ℝ}

theorem cell_scale (y v u e h d j : ℕ) (F : Poly) (f g : ℝ → ℝ) :
    cell y v u e h F (scaleMark d f) (scaleMark j g) =
      f (v/(d:ℝ))*g (u/(j:ℝ)) * cell y v u e h F (fun _ X => μ X) (fun _ Y => μ Y) := by
  simp only [cell,mul_sum]
  refine sum_congr rfl fun E he => sum_congr rfl fun J hj =>
    sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  simp only [scaleMark,(mem_monics.mp (mem_filter.mp he).1).2,
    (mem_monics.mp (mem_filter.mp hj).1).2,mul_ite,mul_zero]
  split <;> ring

theorem rough_factor (hx : ¬rough y X) (F : Poly) (u v h : ℕ) :
    factorRow F X y u v h = 0 := by
  refine sum_eq_zero fun J _ => sum_eq_zero fun Y _ => ite_eq_right ?_
  rintro ⟨hd,_,_,hr⟩
  obtain ⟨E,he⟩ := hd
  rw [he] at hr
  exact hx (rough_mult.mp hr).1

theorem gate_bound (y v u e h : ℕ) (F : Poly) :
    |cell y v u e h F (gate F) (fun _ Y => μ Y)| ≤
      ∑ X ∈ validSet y e F, |factorRow F X y u v h| := by
  let p : Poly → ℝ := fun X => if IsCoprime F X then μ X else 0
  rw [show gate F = fun _ X => p X from rfl,cell_factor]
  have hs : validSet y e F ⊆ monics e :=
    fun _ hx => mem_monics.mpr (mem_valid.mp hx).1
  rw [← sum_subset hs (fun X hx hn => show p X * factorRow F X y u v h = 0 from by
    by_cases hr : rough y X
    · by_cases hc : IsCoprime F X
      · have hp : ¬(normalizedFactors X).Nodup :=
          fun h₁ => hn (mem_valid.mpr ⟨mem_monics.mp hx,hr,
            (squarefree_iff_nodup_normalizedFactors (mem_monics.mp hx).1.ne_zero).mpr h₁,hc.symm⟩)
        simp only [p,ite_eq_left hc,μ,ite_eq_right hp,zero_mul]
      · simp [p,hc]
    · rw [rough_factor hr,mul_zero])]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun X hx => ?_)
  simp only [p,ite_eq_left (mem_valid.mp hx).2.2.2.symm,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (mu_le _)

theorem cell_gap (y v u e h : ℕ) (F : Poly) :
    |cell y v u e h F (fun _ X => μ X) (fun _ Y => μ Y) -
      cell y v u e h F (gate F) (fun _ Y => μ Y)| ≤
      cell y v u e h F (block F) plain := by
  unfold cell
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun E _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun X _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Y _ => ?_)
  simp only [gate,block,plain,mul_one]
  split_ifs with h₁ h₂ <;> simp
  exact (mul_le_of_le_one_left (abs_nonneg _) (mu_le _)).trans (mu_le _)

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFEdgeCofactor

section FFEdgeGrid

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

open Reciprocal
variable {f g : ℝ → ℝ}

def base (n : ℕ) (F : Poly) : ℝ := (𝓺:ℝ)^(n-1) * singular n F

theorem base_pos (n : ℕ) (F : Poly) : 0 < base n F :=
  mul_pos (by positivity) (singular_pos _ _)

def edgeRate (n Q : ℕ) (F : Poly) : ℝ := base n F/(n:ℝ)^4/Q

def EdgeAt (n Q : ℕ) (F : Poly) : Prop :=
  ∀ d j v u : ℕ, Goal n d j → v ≤ d → u ≤ j →
    EdgeCase (v/(d:ℝ)) (u/(j:ℝ)) → u/(j:ℝ) ≤ v/(d:ℝ) →
    (∑ X ∈ validSet (n/Q) (d-v) F, |factorRow F X (n/Q) u v (j-u)|) ≤ edgeRate n Q F

theorem edge_at (hs : EdgeEstimate 1) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F → EdgeAt n Q F := by
  filter_upwards [hs] with Q hQ
  filter_upwards [hQ,eventually_ge_atTop 2] with n h₀ hn F hf d j v u hh hv hu hp hvu
  obtain ⟨h₁,h₂,h₃,h₄⟩ := edge_scales hn hh hv hu hp hvu
  rw [edgeRate,base,← pow_one (Q:ℝ)]
  apply h₀ F hf u v (d-v) (j-u) _ h₁ h₂ h₃ h₄
  · exact fun X hx => mem_valid.mp hx
  · rwa [Nat.add_sub_of_le hv,Nat.add_sub_of_le hu]

def blank (y v u e h : ℕ) (F : Poly) :=
  cell y v u e h F (fun _ X => μ X) (fun _ Y => μ Y)

def lost (y v u e h : ℕ) (F : Poly) :=
  cell y v u e h F (block F) plain

theorem lost_pos (y v u e h : ℕ) (F : Poly) :
    0 ≤ lost y v u e h F := by
  refine sum_nonneg fun E _ => sum_nonneg fun J _ => sum_nonneg fun X _ =>
    sum_nonneg fun Y _ => ?_
  split
  · exact mul_nonneg (bad_nonneg F E X) zero_le_one
  · exact le_rfl

theorem add_error {x z a b : ℝ} (hz : |z| ≤ a) (he : |x-z| ≤ b) : |x| ≤ a+b := by
  calc
    _ = |z + (x-z)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hz he)

theorem blank_side (hh : Goal n d j) (hv : v ≤ d) (hu : u ≤ j)
    (he : EdgeAt n Q F) (hp : EdgeCase (v/(d:ℝ)) (u/(j:ℝ)))
    (hvu : u/(j:ℝ) ≤ v/(d:ℝ)) :
    |blank (n/Q) v u (d-v) (j-u) F| ≤ edgeRate n Q F + lost (n/Q) v u (d-v) (j-u) F := by
  have hg := (gate_bound _ _ _ _ _ _).trans (he d j v u hh hv hu hp hvu)
  have hc := cell_gap (n/Q) v u (d-v) (j-u) F
  exact add_error hg hc

theorem blank_either (hh : Goal n d j) (hv : v ≤ d) (hu : u ≤ j)
    (he : EdgeAt n Q F) (hp : EdgeCase (v/(d:ℝ)) (u/(j:ℝ))) :
    |blank (n/Q) v u (d-v) (j-u) F| ≤ edgeRate n Q F +
      lost (n/Q) v u (d-v) (j-u) F + lost (n/Q) u v (j-u) (d-v) F := by
  rcases le_total (u/(j:ℝ)) (v/(d:ℝ)) with hs|hs
  · exact (blank_side hh hv hu he hp hs).trans (le_add_of_nonneg_right (lost_pos ..))
  · rw [add_right_comm,blank,cell_symm]
    exact (blank_side (reverse hh) hu hv he (edge_swap hp) hs).trans
      (le_add_of_nonneg_right (lost_pos ..))

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFEdgeGrid

section FFEdgeSheet

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

open Reciprocal
variable {f g : ℝ → ℝ}

def ScalarBound (f : ℝ → ℝ) := ∀ s ∈ Set.Icc (0:ℝ) 1, |f s| ≤ 2

def EdgeBand (f g : ℝ → ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ r ∈ Set.Icc (0:ℝ) 1,
    f s ≠ 0 → g r ≠ 0 → EdgeCase s r

theorem rate_pos (n Q : ℕ) (F : Poly) : 0 ≤ edgeRate n Q F :=
  div_nonneg (div_nonneg (base_pos _ _).le (by positivity)) (by positivity)

theorem scale_cell (hh : Goal n d j) (hv : v ≤ d) (hu : u ≤ j)
    (he : EdgeAt n Q F) (hf : ScalarBound f) (hg : ScalarBound g) (hs : EdgeBand f g) :
    |cell (n/Q) v u (d-v) (j-u) F (scaleMark d f) (scaleMark j g)| ≤ 4 *
      (edgeRate n Q F + lost (n/Q) v u (d-v) (j-u) F + lost (n/Q) u v (j-u) (d-v) F) := by
  rw [cell_scale,abs_mul]
  have h₀ := rate_pos n Q F
  have h₁ := lost_pos (n/Q) v u (d-v) (j-u) F
  have h₂ := lost_pos (n/Q) u v (j-u) (d-v) F
  by_cases hp : f (v/(d:ℝ))=0
  · rw [hp,zero_mul,abs_zero,zero_mul]; positivity
  by_cases hq : g (u/(j:ℝ))=0
  · rw [hq,mul_zero,abs_zero,zero_mul]; positivity
  have ha := scale_range hv
  have hb := scale_range hu
  refine mul_le_mul ?_ (blank_either hh hv hu he (hs _ ha _ hb hp hq)) (abs_nonneg _) (by norm_num)
  rw [abs_mul]
  exact (mul_le_mul (hf _ ha) (hg _ hb) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem scale_sheet (hh : Goal n d j) (he : EdgeAt n Q F)
    (hf : ScalarBound f) (hg : ScalarBound g) (hs : EdgeBand f g) :
    |sheet (n/Q) d j F (scaleMark d f) (scaleMark j g)| ≤ 4 *
      (((d:ℝ)+1)*((j:ℝ)+1)*edgeRate n Q F +
        sheet (n/Q) d j F (block F) plain + sheet (n/Q) j d F (block F) plain) := by
  unfold sheet
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun v hv =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu =>
      scale_cell hh (Nat.le_of_lt_succ (mem_range.mp hv))
        (Nat.le_of_lt_succ (mem_range.mp hu)) he hf hg hs))).trans_eq ?_)
  simp only [← mul_sum,sum_add_distrib,lost,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_succ]
  rw [sum_comm (s := range (j+1)) (t := range (d+1))]
  rw [mul_assoc ((d:ℝ)+1) ((j:ℝ)+1),mul_left_comm ((d:ℝ)+1) ((j:ℝ)+1)]

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFEdgeSheet

section FFNormalization

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

open Reciprocal
variable {f g : ℝ → ℝ}


theorem discard_small (hq : 0 < Q) (L M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, discard n Q (n/Q) L M ≤ δ := by
  have hp := (((PolyBound.const (4*(𝓺:ℝ))).mul (PolyBound.arg.pow 2)).mul
    ((PolyBound.const (1+2*(𝓺:ℝ))).mul (PolyBound.arg.add (PolyBound.const 1)))).mul
      (PolyBound.const ((2^Q*L)*(2^Q*M)))
  exact hp.tail hq hδ

theorem inv_limit {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ Q : ℕ in atTop, C/(Q:ℝ) ≤ δ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (C/δ)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1] with Q hq hp
  apply (div_le_iff₀ (by positivity : 0 < (Q:ℝ))).mpr
  rw [mul_comm]
  exact (div_le_iff₀ hδ).mp (hk.le.trans (by exact_mod_cast hq))

theorem weight_le (n : ℕ) (F : Poly) : unitWeight n F ≤ (n:ℝ)^2 / base n F := by
  unfold unitWeight base
  exact div_le_div_of_nonneg_right (by rw [sq];gcongr;exact Nat.sub_le ..)
    (base_pos _ _).le

theorem box_count (hh : Goal n d j) (hn : 1 ≤ n) :
    ((d:ℝ)+1)*((j:ℝ)+1) ≤ 4*(n:ℝ)^2 := by
  unfold Goal at hh
  calc
    _ ≤ (2*(n:ℝ))*(2*n) := by
      have hd : (d:ℝ) ≤ n := by exact_mod_cast (show d ≤ n by omega)
      have hj : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
      have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
      gcongr <;> linarith
    _ = _ := by ring

theorem weight_rate (hh : Goal n d j) (hn : 1 ≤ n) (hq : 0 < Q) (F : Poly) :
    unitWeight n F * (((d:ℝ)+1)*((j:ℝ)+1)*edgeRate n Q F) ≤ 4/(Q:ℝ) := by
  have hb := base_pos n F
  have hr := rate_pos n Q F
  refine (mul_le_mul (weight_le ..) (mul_le_mul_of_nonneg_right (box_count hh hn) hr)
    (by positivity) (by positivity)).trans_eq ?_
  unfold edgeRate
  field_simp

theorem weighted {z : ℝ} (hz : |z| ≤ L) (n : ℕ) (F : Poly) :
    |unitWeight n F * z| ≤ unitWeight n F * L := by
  rw [abs_mul,abs_of_nonneg (unit_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left hz (unit_nonneg _ _)

theorem sample_symm (hh : Goal n d j) (y : ℕ) (F : Poly) (a b : Test Poly) :
    sampleValue y n d j F a b = sampleValue y n j d F b a := by
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [sample_short,sample_long]

theorem signed_oriented (o : Bool) (Q n : ℕ) (F : Poly) (a b : Test Poly) :
    oriented o Q n F a b =
      sampleValue (n/Q) n (leftDegree o n) (rightDegree o n) F a b -
        model (n/Q) (leftDegree o n) a * model (n/Q) (rightDegree o n) b := by
  cases o
  · simp only [oriented,leftDegree,rightDegree,Bool.false_eq_true,ite_false,
      sample_short,discrepancy,LinearMap.flip_apply,LinearMap.sub_apply,product_apply]
    rw [mul_comm]
  · simp only [oriented,leftDegree,rightDegree,ite_true,sample_long,discrepancy,
      LinearMap.sub_apply,product_apply]

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFNormalization

section FFIndexWeight

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}


variable {c b₀ W : Poly → ℝ}


def idx (n v : ℕ) : ℝ := if v=0 then 1 else 1/(n:ℝ)

theorem idx_nonneg (n v : ℕ) : 0 ≤ idx n v := by
  unfold idx
  split <;> positivity

theorem idx_min (hn : 1 ≤ n) (v : ℕ) : 1/(n:ℝ) ≤ idx n v := by
  unfold idx
  split
  · exact div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
  · exact le_rfl

theorem idx_sum (hn : 1 ≤ n) (hd : d ≤ n) :
    ∑ v ∈ range (d+1), idx n v ≤ 2 := by
  rw [sum_range_succ']
  simp only [idx,Nat.succ_ne_zero,ite_false,ite_true,sum_const,card_range,nsmul_eq_mul]
  rw [← mul_div_assoc,mul_one]
  have h₀ : (d:ℝ)/n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity)
  linarith

theorem quotient_bound (hq : 1 ≤ Q) (hy : 1 ≤ n/Q) : (n:ℝ) ≤ 2*(Q:ℝ)*(n/Q:ℕ) := by
  have hh : n ≤ 2*Q*(n/Q) := calc
    _ ≤ Q*(n/Q+1) := (Nat.lt_mul_div_succ n hq).le
    _ ≤ Q*(2*(n/Q)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  exact_mod_cast hh

theorem density_idx (hq : 1 ≤ Q) (hy : 1 ≤ n/Q) (v : ℕ) :
    Degree.R (n/Q) v ≤ 2*Q*idx n v := by
  by_cases hv : v=0
  · rw [hv,idx,ite_eq_left rfl,R_zero,mul_one]
    have hh : (1:ℝ) ≤ Q := by exact_mod_cast hq
    linarith
  · refine (R_crude hy (Nat.pos_of_ne_zero hv)).trans ?_
    have hn : 0 < n := lt_of_lt_of_le hy (Nat.div_le_self _ _)
    rw [idx,ite_eq_right hv,← mul_div_assoc,mul_one,div_le_div_iff₀
      (by positivity) (by positivity),one_mul]
    exact quotient_bound hq hy

theorem weight_avoid (hq : 1 ≤ Q) (hy : 1 ≤ n/Q) (F : Poly) :
    unitWeight n F * ((𝓺:ℝ)^(n-1) * OddGoldbach.avoid (n/Q) F) ≤ 2*(Q:ℝ)^2 := by
  have hh := singular_tail_lower hy (Nat.div_le_self n Q) F
  have hs := singular_pos n F
  have hu := avoid_positive (n/Q) F
  have hx : (n:ℝ) ≤ Q*((n/Q:ℕ)+1:ℝ) := by exact_mod_cast (Nat.lt_mul_div_succ n hq).le
  refine (mul_le_mul_of_nonneg_right (weight_le n F) (by positivity)).trans ?_
  rw [base,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (Q*((n/Q:ℕ)+1:ℝ))^2 * ((𝓺:ℝ)^(n-1)*OddGoldbach.avoid (n/Q) F) := by gcongr
    _ = (Q:ℝ)^2 * (𝓺:ℝ)^(n-1) * (OddGoldbach.avoid (n/Q) F * ((n/Q:ℕ)+1:ℝ)^2) := by ring
    _ ≤ (Q:ℝ)^2 * (𝓺:ℝ)^(n-1) * (2*singular n F) := by
      refine mul_le_mul_of_nonneg_left ((avoid_upper (n/Q) F).trans ?_) (by positivity)
      linarith
    _ = _ := by ring

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFIndexWeight

section FFStrandWeight

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}


theorem weight_main (hq : 1 ≤ Q) (hy : 1 ≤ n/Q) (he : m+v+u=n-1) (hl : 0 ≤ L)
    (e h : ℕ) (F : Poly) :
    unitWeight n F * ((active (n/Q) v u e h F).card *
        ((𝓺:ℝ)^m * OddGoldbach.avoid (n/Q) F * L)) ≤
      8*(Q:ℝ)^4*L*idx n v*idx n u := by
  have hw := unit_nonneg n F
  have hv := idx_nonneg n v
  have hu := idx_nonneg n u
  refine (mul_le_mul_of_nonneg_left (active_density hl he (n/Q) e h F) hw).trans ?_
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  have h₀ := avoid_positive (n/Q) F
  have h₁ := R_nonneg (n/Q) v
  have h₂ := R_nonneg (n/Q) u
  refine le_trans ?_ (le_of_eq (show 2*(Q:ℝ)^2 * (2*Q*idx n v) * (2*Q*idx n u)*L =
    8*(Q:ℝ)^4*L*idx n v*idx n u from by ring))
  gcongr ?_ * ?_ * ?_ * L
  · exact weight_avoid hq hy F
  · exact density_idx hq hy v
  · exact density_idx hq hy u

theorem weight_residual (hn : 1 ≤ n) (F : Poly) (v u K : ℕ) :
    unitWeight n F * ((𝓺:ℝ)^(n-1) * (1/(n:ℝ)^(K+4))) ≤
      4/(n:ℝ)^K * idx n v * idx n u := by
  have hp := singular_pos n F
  have hu := idx_nonneg n u
  have hv := idx_nonneg n v
  calc
    _ ≤ ((n:ℝ)^2 / ((𝓺:ℝ)^(n-1)*(1/4))) * ((𝓺:ℝ)^(n-1)*(1/(n:ℝ)^(K+4))) := by
      refine mul_le_mul_of_nonneg_right ((weight_le n F).trans ?_) (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (singular_lower _ _) (by positivity))
    _ = 4/(n:ℝ)^K * (1/n) * (1/n) := by rw [pow_add];field_simp
    _ ≤ _ := by gcongr <;> exact idx_min hn _

theorem weight_strand (hs : Frame v u e h m) (hf : monicAt n F)
    (he : m+v+u=n-1) (ht : Estimate u v m e h (n/Q) n (1/(Q:ℝ)^(K+4)) (1/(n:ℝ)^(K+4)))
    (hq : 1 ≤ Q) (hy : 1 ≤ n/Q) (hw : ∀ X, |W X| ≤ 1) :
    unitWeight n F * totalStrand (n/Q) v u e h F W ≤
      12/(Q:ℝ)^K * idx n v * idx n u := by
  have hn : Q ≤ n := by simpa using (Nat.le_div_iff_mul_le hq).mp hy
  have hh := mul_le_mul_of_nonneg_left (active_estimate hs hf ht hw) (unit_nonneg n F)
  rw [mul_add,he] at hh
  have h₀ := weight_main hq hy he (by positivity : 0 ≤ 1/(Q:ℝ)^(K+4)) e h F
  have h₁ := weight_residual (hq.trans hn) F v u K
  have h₂ : 4/(n:ℝ)^K*idx n v*idx n u ≤ 4/(Q:ℝ)^K*idx n v*idx n u := by
    have hv := idx_nonneg n v
    have hu := idx_nonneg n u
    gcongr
  refine (hh.trans (add_le_add h₀ (h₁.trans h₂))).trans_eq ?_
  rw [pow_add]
  field_simp
  ring

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFStrandWeight

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFCutGrowth in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFModelTransfer

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

open Reciprocal
variable {f g : ℝ → ℝ}


def InRange (d : ℕ) (S : Finset Poly) := mass (normDeg d) S ∈ Set.Icc (0:ℝ) 1

def cutOne (d : ℕ) (a : Test Poly) : Test Poly := fun S => if InRange d S then a S else 0

def SmallModel (Q n K : ℕ) : Prop :=
  ∀ d : ℕ, n-1 ≤ d → d ≤ n →
  ∀ b : Test Poly, Growth 8 2 b → (∀ S, b S ≠ 0 → mass (normDeg d) S ≤ 6/10) →
    |model (n/Q) d (signed b)| ≤ 1/(Q:ℝ)^K

def ModelEstimate : Prop :=
  ∀ K : ℕ, ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, SmallModel Q n K

theorem inside {X S : Finset Poly} (hg : Good (normDeg d) X) (hs : S ⊆ X) :
    InRange d S := by
  refine ⟨mass_nonneg hg.nonneg hs,?_⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun x hx _ => (hg.1 x hx).le)).trans_eq hg.2

theorem model_one (hd : 0 < d) (y : ℕ) (a : Test Poly) :
    model y d (signed a) = model y d (signed (cutOne d a)) := by
  refine model_congr hd fun X hg => ?_
  unfold signed unsigned
  exact congrArg (_ * ·) (sum_congr rfl fun S hs =>
    (ite_eq_left (inside hg (mem_powerset.mp hs))).symm)

theorem model_hit (hd : 0 < d) (h : model y d (signed a) ≠ 0) :
    ∃ S, InRange d S ∧ a S ≠ 0 := by
  by_contra! he
  have hh : signed (cutOne d a) = 0 := by
    funext X
    simp only [signed,unsigned,Pi.zero_apply]
    rw [sum_eq_zero (fun S _ => show cutOne d a S = 0 from by
      unfold cutOne
      split
      · exact he _ ‹_›
      · rfl),mul_zero]
  exact h (by rw [model_one hd,hh,map_zero])

def LocalSmall (d : ℕ) (a : Test Poly) :=
  ∀ S, InRange d S → |a S| ≤ 2

def Short (d j : ℕ) (a b : Test Poly) : Prop :=
  ∀ S T, InRange d S → InRange j T → a S ≠ 0 → b T ≠ 0 →
    mass (normDeg d) S ≤ 6/10 ∧ mass (normDeg j) T ≤ 6/10

theorem small_one (hn : 2 ≤ n) (hm : SmallModel Q n K) (hd : n-1 ≤ d) (hd' : d ≤ n)
    (ha : LocalSmall d a) (hs : ∀ S, InRange d S → a S ≠ 0 → mass (normDeg d) S ≤ 6/10) :
    |model (n/Q) d (signed a)| ≤ 1/(Q:ℝ)^K := by
  rw [model_one (d := d) (by omega)]
  refine hm d hd hd' _ ?_ ?_
  · intro S
    have h₁ : 1 ≤ colors 8 S := one_le_pow₀ (by norm_num : (1:ℝ) ≤ (8:ℕ))
    have h₂ : |cutOne d a S| ≤ 2 := by
      unfold cutOne
      split
      · exact ha _ ‹_›
      · norm_num
    linarith only [h₁,h₂]
  · intro S he
    unfold cutOne at he
    split at he
    · exact hs S ‹_› he
    · contradiction

theorem small_both (hn : 2 ≤ n) (hh : Goal n d j) (hm : SmallModel Q n 1)
    (hq : 1 ≤ Q) (ha : LocalSmall d a) (hb : LocalSmall j b) (hs : Short d j a b) :
    |model (n/Q) d (signed a) * model (n/Q) j (signed b)| ≤ 1/(Q:ℝ) := by
  obtain ⟨l,h⟩ := adj hh
  obtain ⟨hd,hd',hj,hj',_⟩ := h.range
  by_cases hx : model (n/Q) d (signed a)=0
  · rw [hx,zero_mul,abs_zero];positivity
  by_cases hy : model (n/Q) j (signed b)=0
  · rw [hy,mul_zero,abs_zero];positivity
  obtain ⟨S,hS,hs'⟩ := model_hit (by omega) hx
  obtain ⟨T,hT,ht'⟩ := model_hit (by omega) hy
  have h₁ := small_one hn hm hd hd' ha (fun U hu hp => (hs _ _ hu hT hp ht').1)
  have h₂ := small_one hn hm hj hj' hb (fun U hu hp => (hs _ _ hS hu hs' hp).2)
  rw [pow_one] at h₁ h₂
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (h₂.trans
    (div_le_one_of_le₀ (by exact_mod_cast hq) (by positivity)))).trans h₁

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFModelTransfer

section FFLayer

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}


def layer (Q n d j : ℕ) (F : Poly) (k t : Kernel) (v u : ℕ) : ℝ :=
  unitWeight n F * cell (n/Q) v u (d-v) (j-u) F k t

theorem layer_total (Q n d j : ℕ) (F : Poly) (k t : Kernel) :
    unitWeight n F * sheet (n/Q) d j F k t =
      ∑ v ∈ range (d+1), ∑ u ∈ range (j+1), layer Q n d j F k t v u := by
  simp only [sheet,mul_sum,layer]

theorem layer_flip (Q n d j : ℕ) (F : Poly) (k t : Kernel) (v u : ℕ) :
    layer Q n d j F k t v u = layer Q n j d F t k u v := by
  rw [layer,layer,cell_symm]

theorem layer_hit (hp : layer Q n d j F (sep F c W) (sep F b₀ μ) v u ≠ 0) :
    ∃ E ∈ validSet (n/Q) v F, ∃ J ∈ validSet (n/Q) u F, c E ≠ 0 ∧ b₀ J ≠ 0 := by
  by_contra! ht
  apply hp
  rw [layer,cell_sum]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun E he => sum_eq_zero fun J hj => ?_)
  by_cases h₀ : c E=0
  · rw [h₀,zero_mul,zero_mul]
  · rw [ht _ he _ hj h₀,mul_zero,zero_mul]

def Unit (f : Poly → ℝ) := ∀ X, |f X| ≤ 1

theorem mu_unit : Unit μ := mu_le

theorem coeff_unit (ha : ∀ S, |a S| ≤ 1) : Unit (coeff a) :=
  fun E => (coeff_abs a E).trans_le (ha _)

theorem layer_strand (hc : Unit c) (hb : Unit b₀) (W : Poly → ℝ)
    (Q n d j : ℕ) (F : Poly) (v u : ℕ) :
    |layer Q n d j F (sep F c W) (sep F b₀ μ) v u| ≤
      unitWeight n F * totalStrand (n/Q) v u (d-v) (j-u) F W := by
  have hp := cell_abs (F := F) (y := n/Q) (v := v) (u := u) (fun E _ => hc E)
    (fun J _ => hb J) zero_le_one W (d-v) (j-u)
  rw [one_mul,one_mul] at hp
  exact weighted hp _ _

/-- Upper bound for the row length and gap used in the pattern partition. -/
structure BandRegion (n A u v m e h f : ℕ) : Prop where
  target : f ≤ n
  exterior : v ≤ n
  free : m ≤ n
  left : u+m ≤ e
  left' : e ≤ u+m+1
  right : v+m ≤ h
  right' : h ≤ v+m+1
  separated : u+Nat.sqrt n ≤ v
  split : v+u+m=n-1
  space : 3*(v-u)+u+100*(n/A) ≤ m

def FarAt (A K Q n : ℕ) : Prop :=
  ∀ {u v m e h : ℕ}, BandRegion n A u v m e h n →
    Estimate u v m e h (n/Q) n (1/(Q:ℝ)^(K+4)) (1/(n:ℝ)^(K+4))

/-- Only the part outside the free-multiplier range requires another estimate. -/
def RowExtension : Prop :=
  ∀ A K : ℕ, 0 < A → ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ {u v m e h : ℕ}, BandRegion n A u v m e h n →
      m < (𝓹-1)*(v-u)+30*(n/A) →
      Estimate u v m e h (n/Q) n (1/(Q:ℝ)^(K+4)) (1/(n:ℝ)^(K+4))

theorem rowExtension_three (ht : 𝓹 = 3) : RowExtension := by
  intro A K _
  refine Filter.Eventually.of_forall fun Q => Filter.Eventually.of_forall ?_
  intro n u v m e h hg hl
  rw [ht] at hl
  have := hg.space
  omega

theorem far_at (hrw : RowExtension) (A K : ℕ) (ha : 0 < A) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, FarAt A K Q n := by
  filter_upwards [row_uniform (𝓹*A) (K+4) (K+4) (Nat.mul_pos char_pos ha),hrw A K ha] with Q hQ hE
  filter_upwards [hQ,hE] with n hn hwide u v m e h hp
  rcases lt_or_ge m ((𝓹-1)*(v-u)+30*(n/A)) with hw | hw
  · exact hwide hp hw
  have hd : 𝓹*(n/(𝓹*A)) ≤ n/A := by
    rw [mul_comm 𝓹 A,← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  intro F
  exact hn ⟨hp.target,hp.exterior,hp.free,hp.left,hp.left',hp.right,hp.right',hp.separated,
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _) hw⟩ (F := F)

theorem layer_far (hh : Goal n d j) (hf : monicAt n F)
    (hq : 1 ≤ Q) (hy : 1 ≤ n/Q) (hs : FarAt A K Q n)
    (hd : u+Nat.sqrt n ≤ v) (hm : v+u+3*(v-u)+u+100*(n/A) ≤ n-1)
    (hc : Unit c) (hw : Unit W) (hb : Unit b₀) :
    |layer Q n d j F (sep F c W) (sep F b₀ μ) v u| ≤
      12/(Q:ℝ)^K * idx n v * idx n u := by
  let m := n-1-v-u
  have hn : 1 ≤ n := hy.trans (Nat.div_le_self _ _)
  have he : v+u+m=n-1 := by unfold m;omega
  have h₀ := frame_of hh hn he
  have ht : BandRegion n A u v m (d-v) (j-u) n := by
    unfold Goal at hh
    constructor <;> omega
  exact (layer_strand hc hb W Q n d j F v u).trans
    (weight_strand h₀ hf (by omega) (hs ht) hq hy hw)

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFLayer

section FFCorridor

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}


def thinCost (Q : ℕ) : ℝ := 8*(Q:ℝ)^4*sieveCost

theorem thin_pos (Q : ℕ) : 0 ≤ thinCost Q :=
  mul_nonneg (by positivity) sieveCost_pos.le

theorem layer_thin (hh : Goal n d j) (F : Poly) (hq : 1 ≤ Q) (hy : 1 ≤ n/Q)
    (hv : 0 < v) (hu : 0 < u) (hm : v+u+3+8*(n/Q) ≤ n-1)
    (hc : Unit c) (hw : Unit W) (hb : Unit b₀) :
    |layer Q n d j F (sep F c W) (sep F b₀ μ) v u| ≤ thinCost Q / (n:ℝ)^2 := by
  let m := n-1-v-u
  have he : v+u+m=n-1 := by unfold m;omega
  have hs := frame_of hh (hy.trans (Nat.div_le_self _ _)) he
  have hr := active_trivial hs F hw hy (by omega)
  refine ((layer_strand hc hb W Q n d j F v u).trans
    ((mul_le_mul_of_nonneg_left hr (unit_nonneg n F)).trans
      (weight_main hq hy (show m+v+u=n-1 by omega) sieveCost_pos.le (d-v) (j-u) F))).trans_eq ?_
  rw [idx,idx,ite_eq_right hv.ne',ite_eq_right hu.ne',thinCost]
  ring

def near (n v u : ℕ) := v ≤ u + Nat.sqrt n ∧ u ≤ v + Nat.sqrt n

def fee (Q n K v u : ℕ) : ℝ :=
  12/(Q:ℝ)^K * idx n v * idx n u +
    if near n v u then thinCost Q/(n:ℝ)^2 else 0

theorem fee_nonneg (Q n K v u : ℕ) : 0 ≤ fee Q n K v u := by
  have h₁ := idx_nonneg n v
  have h₂ := idx_nonneg n u
  have h₃ := thin_pos Q
  unfold fee
  split <;> positivity

theorem fee_flip (Q n K v u : ℕ) : fee Q n K v u = fee Q n K u v := by
  rw [fee,fee,mul_right_comm,show near n v u = near n u v by exact propext and_comm]

theorem fee_far (Q n K v u : ℕ) :
    12/(Q:ℝ)^K * idx n v * idx n u ≤ fee Q n K v u := by
  have h₃ := thin_pos Q
  refine le_add_of_nonneg_right ?_
  split <;> positivity

theorem fee_near (Q K : ℕ) (hs : near n v u) :
    thinCost Q/(n:ℝ)^2 ≤ fee Q n K v u := by
  have h₁ := idx_nonneg n v
  have h₂ := idx_nonneg n u
  rw [fee,ite_eq_left hs]
  exact le_add_of_nonneg_left (by positivity)

theorem valid_min (he : E ∈ validSet y v F) (hv : 0 < v) : y < v := by
  by_contra! hh
  have hz := no_rough hv hh
  have ht := valid_sub y v F he
  rw [show rawSet y v = ∅ from hz] at ht
  exact notMem_empty _ ht

theorem thin_positive (hy : Nat.sqrt n < n/Q)
    (he : E ∈ validSet (n/Q) v F) (hj : J ∈ validSet (n/Q) u F)
    (hvu : near n v u) (h₀ : v ≠ 0 ∨ u ≠ 0) : 0 < v ∧ 0 < u := by
  unfold near at hvu
  have h₁ := valid_min he
  have h₂ := valid_min hj
  omega

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFCorridor

section FFEmptyCell

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}


def originSum (y n : ℕ) (F : Poly) : ℝ :=
  ∑ G ∈ monics (n-1),
    if rough y G ∧ rough y (F-G) then μ G * μ (F-G) else 0

def OriginAt (Q n K : ℕ) (F : Poly) := |originSum (n/Q) n F| ≤
  base n F/(n:ℝ)^2/(Q:ℝ)^K

def OriginEstimate : Prop :=
  ∀ K, ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F → OriginAt Q n K F

theorem valid_null (y : ℕ) (F : Poly) : validSet y 0 F = {1} := by
  ext E
  rw [mem_valid,mem_singleton]
  refine ⟨fun h => eq_one_of_monic_natDegree_zero h.1.1 h.1.2,?_⟩
  rintro rfl
  exact ⟨⟨monic_one,natDegree_one⟩,fun _ hp hd =>
    (mem_primeSet.mp hp).2.1.not_isUnit (isUnit_of_dvd_one hd),squarefree_one,isCoprime_one_left⟩

theorem strand_null (hn : 0 < n) (hf : monicAt n F) (y : ℕ) :
    strand y n (n-1) F 1 1 μ = originSum y n F := by
  rw [strand_double,sum_comm,originSum]
  refine sum_congr rfl fun G hg => ?_
  have hh := other_degree hn hf (show monicAt (n-1) G from mem_monics.mp hg)
  rw [sum_eq_single_of_mem (F-G) (mem_monics.mpr hh)]
  · simp only [one_mul,sub_add_cancel,true_and]
    simp only [and_comm,mul_comm]
  · intro X _ hh
    simp only [one_mul]
    exact ite_eq_right fun hp => hh (eq_sub_iff_add_eq.mpr hp.1)

theorem null_long (hn : 1 ≤ n) (hf : monicAt n F) (ho : OriginAt Q n K F)
    (hc : Unit c) (hb : Unit b₀) :
    |layer Q n n (n-1) F (sep F c μ) (sep F b₀ μ) 0 0| ≤
      1/(Q:ℝ)^K := by
  rw [layer,cell_sum,Nat.sub_zero,Nat.sub_zero,valid_null,sum_singleton,sum_singleton,
    strand_null hn hf]
  refine (weighted (z := c 1 * b₀ 1 * originSum (n/Q) n F) (L := base n F/(n:ℝ)^2/(Q:ℝ)^K)
    ?_ n F).trans ?_
  · rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) (hc 1)).trans (hb 1))).trans ho
  · have hp := base_pos n F
    refine (mul_le_mul_of_nonneg_right (weight_le ..) (by positivity)).trans_eq ?_
    rw [← mul_div_assoc,div_mul_div_cancel₀ hp.ne',div_self (by positivity)]

theorem null_bound (hh : Goal n d j) (hn : 1 ≤ n) (hf : monicAt n F) (ho : OriginAt Q n K F)
    (hc : Unit c) (hb : Unit b₀) :
    |layer Q n d j F (sep F c μ) (sep F b₀ μ) 0 0| ≤ fee Q n K 0 0 := by
  have ht : 1/(Q:ℝ)^K ≤ fee Q n K 0 0 := by
    refine le_trans ?_ (fee_far ..)
    simp only [idx,ite_true,mul_one]
    gcongr
    norm_num
  refine le_trans ?_ ht
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact null_long hn hf ho hc hb
  · rw [layer_flip]
    exact null_long hn hf ho hb hc

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFEmptyCell

section FFNearSum

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}


theorem near_size (n v j : ℕ) :
    ((range (j+1)).filter (near n v)).card ≤ 2*Nat.sqrt n+1 := by
  have hs : (range (j+1)).filter (near n v) ⊆
      Icc (v-Nat.sqrt n) (v+Nat.sqrt n) := by
    intro u hu
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hu).2
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  refine (card_le_card hs).trans ?_
  rw [Nat.card_Icc]
  omega

theorem far_sum (hn : 1 ≤ n) (hh : Goal n d j) (Q K : ℕ) :
    (∑ v ∈ range (d+1), ∑ u ∈ range (j+1),
      12/(Q:ℝ)^K * idx n v * idx n u) ≤ 48/(Q:ℝ)^K := by
  obtain ⟨l,h⟩ := adj hh
  have hd := idx_sum hn h.range.2.1
  have hj := idx_sum hn h.range.2.2.2.1
  simp only [← mul_sum,← sum_mul]
  have hx : 0 ≤ ∑ u ∈ range (j+1), idx n u := sum_nonneg fun _ _ => idx_nonneg ..
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 12/(Q:ℝ)^K))
    hj hx (by positivity)).trans_eq ?_
  ring

theorem near_sum (hn : 1 ≤ n) (hd : d ≤ n) (j Q : ℕ) :
    (∑ v ∈ range (d+1), ∑ u ∈ range (j+1),
      if near n v u then thinCost Q/(n:ℝ)^2 else 0) ≤
      (2*(n:ℝ))*(2*Nat.sqrt n+1:ℝ)*(thinCost Q/(n:ℝ)^2) := by
  have ht := thin_pos Q
  have hi (v : ℕ) : (∑ u ∈ range (j+1), if near n v u then thinCost Q/(n:ℝ)^2 else 0) ≤
      (2*Nat.sqrt n+1:ℝ)*(thinCost Q/(n:ℝ)^2) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_size n v j) (by positivity)
  refine (sum_le_sum (fun v _ => hi v)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc]
  have hu : (↑(d+1):ℝ) ≤ 2*n := by exact_mod_cast (show d+1 ≤ 2*n by omega)
  gcongr

theorem root_ge (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (Nat.sqrt n:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop (k*k)] with n hn
  exact hk.le.trans (by exact_mod_cast Nat.le_sqrt.mpr hn)

theorem small_root (A : ℕ) (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, Nat.sqrt n < n/A := by
  filter_upwards [eventually_ge_atTop ((2*A)*(2*A))] with n hn
  have hp := Nat.le_sqrt.mpr hn
  apply (Nat.le_div_iff_mul_le ha).mpr
  have hs := Nat.sqrt_le n
  nlinarith

theorem near_budget (hq : 1 ≤ Q) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2*(n:ℝ)*(2*Nat.sqrt n+1:ℝ)*(thinCost Q/(n:ℝ)^2) ≤
      1/(Q:ℝ)^K := by
  filter_upwards [root_ge (6*thinCost Q*(Q:ℝ)^K),root_ge 1,eventually_ge_atTop 1]
    with n he hp hn
  have hs : (Nat.sqrt n:ℝ)*Nat.sqrt n ≤ n := by exact_mod_cast Nat.sqrt_le n
  have ht := thin_pos Q
  have hb : 2*(2*Nat.sqrt n+1:ℝ)*thinCost Q*(Q:ℝ)^K ≤ n := by
    calc
      _ ≤ (6*(Nat.sqrt n:ℝ))*thinCost Q*(Q:ℝ)^K := by gcongr ?_ * thinCost Q * (Q:ℝ)^K; linarith
      _ = (Nat.sqrt n:ℝ)*(6*thinCost Q*(Q:ℝ)^K) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity)).trans hs
  field_simp
  linarith only [hb]

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFNearSum

section FFRowCharges

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}


def widthConst : ℕ := 16384000000000000000000000000

theorem width_pos : 1 ≤ widthConst := by decide

theorem margin_size (hn : widthConst ≤ n) :
    (100:ℝ)*(n/widthConst:ℕ)+10 ≤ margin*n := by
  have h₁ : (1:ℝ) ≤ (n/widthConst:ℕ) := by
    exact_mod_cast Nat.div_pos hn width_pos
  have h₂ : (↑(n/widthConst):ℝ) * widthConst ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n widthConst
  norm_num only [margin,Grid.q,widthConst,Grid.D,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

def Fees (Q n K : ℕ) : Prop :=
  ∀ d j, Goal n d j → (∑ v ∈ range (d+1), ∑ u ∈ range (j+1), fee Q n K v u) ≤
    49/(Q:ℝ)^K

theorem fees (hq : 1 ≤ Q) (K : ℕ) : ∀ᶠ n : ℕ in atTop, Fees Q n K := by
  filter_upwards [near_budget hq K,eventually_ge_atTop 1] with n h₁ hn d j hh
  obtain ⟨l,h⟩ := adj hh
  simp only [fee,sum_add_distrib]
  exact (add_le_add (far_sum hn hh Q K) ((near_sum hn h.range.2.1 j Q).trans h₁)).trans_eq (by ring)

structure Control (Q n K : ℕ) : Prop where
  q : 1 ≤ Q
  nPos : 2 ≤ n
  height : 1 ≤ n/Q
  root : Nat.sqrt n < n/Q
  large : widthConst ≤ n
  fine : n/Q ≤ n/widthConst
  charges : Fees Q n K
  far : FarAt widthConst K Q n

theorem control (hrw : RowExtension) (K : ℕ) : ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Control Q n K := by
  filter_upwards [far_at hrw widthConst K width_pos,eventually_ge_atTop widthConst] with Q hf he
  have hq := width_pos.trans he
  filter_upwards [hf,fees hq K,small_root Q hq,eventually_ge_atTop Q,eventually_ge_atTop 2]
    with n hr ht hs hn hn'
  exact ⟨hq,hn',Nat.div_pos hn hq,hs,he.trans hn,Nat.div_le_div_left he width_pos,ht,hr⟩

theorem Control.room (h₀ : Control Q n K) (hh : Goal n d j) (hv : v ≤ d) (hu : u ≤ j)
    (hp : 4*(v/(d:ℝ))+margin ≤ 1+u/(j:ℝ)) :
    4*v+100*(n/widthConst)+8 ≤ n+u := by
  have h₁ := (ratio_range h₀.nPos hh hv).1
  have h₂ := (ratio_range h₀.nPos (reverse hh) hu).2
  have h₃ := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) n)
  have ht : 4*(v:ℝ) + 100*(n/widthConst:ℕ)+8 ≤ n+u := by
    linarith only [h₁,h₂,h₃,margin_size h₀.large]
  exact_mod_cast ht

theorem Control.three (h₀ : Control Q n K) {r : ℝ} (hh : Goal n d j) (hv : v ≤ d)
    (hu : u ≤ j) (hs : v/(d:ℝ) ≤ r) (hp : r+2*(u/(j:ℝ))+margin ≤ 1) :
    v+2*u+n/widthConst ≤ n-1 := by
  have h₁ := (ratio_range h₀.nPos hh hv).1
  have h₂ := (ratio_range h₀.nPos (reverse hh) hu).1
  have h₃ := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) n)
  have h₄ := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)
  have ht : (v:ℝ)+2*u+100*(n/widthConst:ℕ)+1 ≤ n := by
    linarith only [h₁,h₂,h₃,h₄,margin_size h₀.large]
  have hl : v+2*u+100*(n/widthConst)+1 ≤ n := by exact_mod_cast ht
  omega

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFRowCharges

section FFRowCover

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}


theorem Control.cover (p : Control Q n K) (hh : Goal n d j) (hf : monicAt n F)
    (hv : v ≤ d) (hu : u ≤ j) (hv' : 0 < v) (hvu : u ≤ v)
    (he : E ∈ validSet (n/Q) v F) (hj : J ∈ validSet (n/Q) u F)
    (hp : 4*(v/(d:ℝ))+margin ≤ 1+u/(j:ℝ))
    (hc : Unit c) (hw : Unit W) (hb : Unit b₀) :
    |layer Q n d j F (sep F c W) (sep F b₀ μ) v u| ≤ fee Q n K v u := by
  have hr := p.room hh hv hu hp
  by_cases hn : u+Nat.sqrt n ≤ v
  · exact (layer_far hh hf p.q p.height p.far hn (by omega) hc hw hb).trans (fee_far ..)
  · have ht : near n v u := ⟨by omega,by omega⟩
    have hu' := (thin_positive p.root he hj ht (Or.inl hv'.ne')).2
    have hs := p.fine
    exact (layer_thin hh F p.q p.height hv' hu' (by omega) hc hw hb).trans (fee_near Q K ht)

def DirectBand (d j : ℕ) (a b : Test Poly) : Prop :=
  ∀ S T, a S ≠ 0 → b T ≠ 0 →
    4*mass (normDeg d) S+margin ≤ 1+mass (normDeg j) T ∧
    4*mass (normDeg j) T+margin ≤ 1+mass (normDeg d) S

theorem direct_short (h : DirectBand d j a b) : Short d j a b := by
  intro S T _ _ hs ht
  obtain ⟨hx,hy⟩ := h _ _ hs ht
  have hm : 0 ≤ margin := by norm_num [margin,Grid.q,Grid.D]
  constructor <;> linarith

theorem local_one (d : ℕ) (ha : ∀ S, |a S| ≤ 1) : LocalSmall d a :=
  fun S _ => (ha S).trans (by norm_num)

theorem coeff_ne (hc : coeff a E ≠ 0) : a (factors E) ≠ 0 :=
  right_ne_zero_of_mul hc

theorem Control.nonempty_cell (p : Control Q n K) (hh : Goal n d j) (hf : monicAt n F)
    (hv : v ≤ d) (hu : u ≤ j) (hn : v ≠ 0 ∨ u ≠ 0)
    (ha : ∀ S, |a S| ≤ 1) (hb : ∀ S, |b S| ≤ 1) (hs : DirectBand d j a b) :
    |layer Q n d j F (twist F a) (twist F b) v u| ≤ fee Q n K v u := by
  rw [twist_sep,twist_sep]
  by_cases hz : layer Q n d j F (sep F (coeff a) μ) (sep F (coeff b) μ) v u = 0
  · rw [hz,abs_zero]; exact fee_nonneg ..
  obtain ⟨E,he,J,hj,h₁,h₂⟩ := layer_hit hz
  have ht := hs _ _ (coeff_ne h₁) (coeff_ne h₂)
  rw [mass_sample _ (mem_filter.mp he).1,mass_sample _ (mem_filter.mp hj).1] at ht
  rcases le_total u v with huv|huv
  · exact p.cover hh hf hv hu (by omega) huv he hj ht.1 (coeff_unit ha) mu_unit (coeff_unit hb)
  · rw [fee_flip,layer_flip]
    exact p.cover (reverse hh) hf hu hv (by omega) huv hj he ht.2
      (coeff_unit hb) mu_unit (coeff_unit ha)

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFRowCover

end
