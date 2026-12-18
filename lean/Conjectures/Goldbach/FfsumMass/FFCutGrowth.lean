import Conjectures.Goldbach.FfsumMass.FFRowFrame
import Conjectures.Goldbach.FfsumMass.PatternEdgeLaw
import Conjectures.Goldbach.FfsumMass.PatternSquarePrice
import Conjectures.Goldbach.FfsumMass.FFScreenError
import Conjectures.Goldbach.FfsumMass.PatternHalfShift

section FFStrand

namespace FFSum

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
  have hz (t : Poly) : Critical.phase 0 t = 1 := (Critical.phase_one _ _).mpr rfl
  rw [strand_param hs he hj hc ho]
  simp only [realRow,correlation,rowSign,hz,mul_one]
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]

end Pattern.Degree.Assembly
end
end FFSum

end FFStrand

section FFSeparated

namespace FFSum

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
end FFSum

end FFSeparated

section FFActiveRows

namespace FFSum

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
      (active y v u e h F).card * (3^m * FFSum.avoid y F * η) + 3^(m+v+u) * τ := by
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
end FFSum

end FFActiveRows

section FFStrandTrivial

namespace FFSum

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
    |strand y e h F E J W| ≤ 3^m * FFSum.avoid y F * sieveCost := by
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
      (active y v u e h F).card * (3^m * FFSum.avoid y F * sieveCost) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨P,R,ht⟩ := valid_origin hp
  exact strand_major hs ht hw hy hm

theorem active_density (hb : 0 ≤ L) (he : m+v+u=n-1) (y e h : ℕ) (F : Poly) :
    (active y v u e h F).card * (3^m * FFSum.avoid y F * L) ≤
      3^(n-1) * FFSum.avoid y F * Degree.R y v * Degree.R y u * L := by
  have hp := avoid_positive y F
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (active_card y v u e h F)) (show (0:ℝ) ≤ 3^m * FFSum.avoid y F * L by positivity)).trans_eq ?_
  rw [← he,pow_add,pow_add,Nat.cast_mul]
  unfold Degree.R density rawSet
  field_simp

end Pattern.Degree.Assembly
end
end FFSum

end FFStrandTrivial

section FFCellRows

namespace FFSum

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
end FFSum

end FFCellRows

section FFEdgeCofactor

namespace FFSum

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
end FFSum

end FFEdgeCofactor

section FFEdgeGrid

namespace FFSum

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

def base (n : ℕ) (F : Poly) : ℝ := 3^(n-1) * singular n F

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
end FFSum

end FFEdgeGrid

section FFEdgeSheet

namespace FFSum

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
end FFSum

end FFEdgeSheet

section FFNormalization

namespace FFSum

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
  have hp := (((PolyBound.const 12).mul (PolyBound.arg.pow 2)).mul
    ((PolyBound.const 7).mul (PolyBound.arg.add (PolyBound.const 1)))).mul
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
end FFSum

end FFNormalization

section FFIndexWeight

namespace FFSum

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
    unitWeight n F * (3^(n-1) * FFSum.avoid (n/Q) F) ≤ 2*(Q:ℝ)^2 := by
  have hh := singular_tail_lower hy (Nat.div_le_self n Q) F
  have hs := singular_pos n F
  have hu := avoid_positive (n/Q) F
  have hx : (n:ℝ) ≤ Q*((n/Q:ℕ)+1:ℝ) := by exact_mod_cast (Nat.lt_mul_div_succ n hq).le
  refine (mul_le_mul_of_nonneg_right (weight_le n F) (by positivity)).trans ?_
  rw [base,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (Q*((n/Q:ℕ)+1:ℝ))^2 * (3^(n-1)*FFSum.avoid (n/Q) F) := by gcongr
    _ = (Q:ℝ)^2 * 3^(n-1) * (FFSum.avoid (n/Q) F * ((n/Q:ℕ)+1:ℝ)^2) := by ring
    _ ≤ (Q:ℝ)^2 * 3^(n-1) * (2*singular n F) := by
      refine mul_le_mul_of_nonneg_left ((avoid_upper (n/Q) F).trans ?_) (by positivity)
      linarith
    _ = _ := by ring

end Pattern.Degree.Assembly
end
end FFSum

end FFIndexWeight

section FFStrandWeight

namespace FFSum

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
        (3^m * FFSum.avoid (n/Q) F * L)) ≤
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
    unitWeight n F * (3^(n-1) * (1/(n:ℝ)^(K+4))) ≤
      4/(n:ℝ)^K * idx n v * idx n u := by
  have hp := singular_pos n F
  have hu := idx_nonneg n u
  have hv := idx_nonneg n v
  calc
    _ ≤ ((n:ℝ)^2 / ((3:ℝ)^(n-1)*(1/4))) * (3^(n-1)*(1/(n:ℝ)^(K+4))) := by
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
end FFSum

end FFStrandWeight

section FFModelTransfer

namespace FFSum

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
end FFSum

end FFModelTransfer

section FFLayer

namespace FFSum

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

def FarAt (A K Q n : ℕ) : Prop :=
  ∀ {u v m e h : ℕ}, Region n A u v m e h n →
    Estimate u v m e h (n/Q) n (1/(Q:ℝ)^(K+4)) (1/(n:ℝ)^(K+4))

theorem far_at (A K : ℕ) (ha : 0 < A) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, FarAt A K Q n := by
  filter_upwards [row_uniform A (K+4) (K+4) ha] with Q hQ
  filter_upwards [hQ] with n hn u v m e h hp
  exact hn hp

theorem layer_far (hh : Goal n d j) (hf : monicAt n F)
    (hq : 1 ≤ Q) (hy : 1 ≤ n/Q) (hs : FarAt A K Q n)
    (hd : u+Nat.sqrt n ≤ v) (hm : v+u+2*(v-u)+100*(n/A) ≤ n-1)
    (hc : Unit c) (hw : Unit W) (hb : Unit b₀) :
    |layer Q n d j F (sep F c W) (sep F b₀ μ) v u| ≤
      12/(Q:ℝ)^K * idx n v * idx n u := by
  let m := n-1-v-u
  have hn : 1 ≤ n := hy.trans (Nat.div_le_self _ _)
  have he : v+u+m=n-1 := by unfold m;omega
  have h₀ := frame_of hh hn he
  have ht : Region n A u v m (d-v) (j-u) n := by
    unfold Goal at hh
    constructor <;> omega
  exact (layer_strand hc hb W Q n d j F v u).trans
    (weight_strand h₀ hf (by omega) (hs ht) hq hy hw)

end Pattern.Degree.Assembly
end
end FFSum

end FFLayer

section FFCorridor

namespace FFSum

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
end FFSum

end FFCorridor

section FFEmptyCell

namespace FFSum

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
end FFSum

end FFEmptyCell

section FFNearSum

namespace FFSum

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
end FFSum

end FFNearSum

section FFRowCharges

namespace FFSum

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


def widthConst : ℕ := 1000 * Grid.D

theorem width_pos : 1 ≤ widthConst := by norm_num [widthConst,Grid.D]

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

theorem control (K : ℕ) : ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Control Q n K := by
  filter_upwards [far_at widthConst K width_pos,eventually_ge_atTop widthConst] with Q hf he
  have hq := width_pos.trans he
  filter_upwards [hf,fees hq K,small_root Q hq,eventually_ge_atTop Q,eventually_ge_atTop 2]
    with n hr ht hs hn hn'
  exact ⟨hq,hn',Nat.div_pos hn hq,hs,he.trans hn,Nat.div_le_div_left he width_pos,ht,hr⟩

theorem Control.room (h₀ : Control Q n K) (hh : Goal n d j) (hv : v ≤ d) (hu : u ≤ j)
    (hp : 3*(v/(d:ℝ))+margin ≤ 1+u/(j:ℝ)) :
    3*v+100*(n/widthConst)+8 ≤ n+u := by
  have h₁ := (ratio_range h₀.nPos hh hv).1
  have h₂ := (ratio_range h₀.nPos (reverse hh) hu).2
  have h₃ := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) n)
  have ht : 3*(v:ℝ) + 100*(n/widthConst:ℕ)+8 ≤ n+u := by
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
end FFSum

end FFRowCharges

section FFRowCover

namespace FFSum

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
    (hp : 3*(v/(d:ℝ))+margin ≤ 1+u/(j:ℝ))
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
    3*mass (normDeg d) S+margin ≤ 1+mass (normDeg j) T ∧
    3*mass (normDeg j) T+margin ≤ 1+mass (normDeg d) S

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
end FFSum

end FFRowCover

section FFEdgeActual

namespace FFSum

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


theorem scaled_rating (hh : Goal n d j) (hn : 1 ≤ n) (hq : 0 < Q) (ht : monicAt n F)
    (he : EdgeAt n Q F) (hf : ScalarBound f) (hg : ScalarBound g) (hs : EdgeBand f g)
    (h₁ : discard n Q (n/Q) 1 1 ≤ 1/Q) (h₂ : discard n Q (n/Q) 2 2 ≤ 1/Q) :
    |sampleValue (n/Q) n d j F (signed (scalar (normDeg d) f)) (signed (scalar (normDeg j) g))| ≤
      25/(Q:ℝ) := by
  obtain ⟨l,h⟩ := adj hh
  obtain ⟨r,hr⟩ := adj (reverse hh)
  have h₀ := (sample_error h ht (scale_lift _ _ _ f) (scale_lift _ _ _ g)
    (scale_bounded hf _ _) (scale_bounded hg _ _) (by norm_num) (by norm_num)
    (factor_capacity hq h.range.2.1) (factor_capacity hq h.range.2.2.2.1)).trans h₂
  have h₃ := weighted (scale_sheet hh he hf hg hs) n F
  rw [mul_left_comm _ (4:ℝ),mul_add (unitWeight n F),mul_add (unitWeight n F)] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (weight_rate hh hn hq F) ((block_total h ht hq).trans h₁))
      ((block_total hr ht hq).trans h₁)) (by norm_num : (0:ℝ) ≤ 4))
  exact (add_error h₄ h₀).trans_eq (by ring)

def EdgeActual (n Q : ℕ) (F : Poly) : Prop :=
  ∀ d j, Goal n d j → ∀ f g : ℝ → ℝ, ScalarBound f → ScalarBound g → EdgeBand f g →
    |sampleValue (n/Q) n d j F (signed (scalar (normDeg d) f)) (signed (scalar (normDeg j) g))| ≤
      rowError/2

theorem half_pos : 0 < rowError / 2 := by norm_num [rowError,epsilon]

theorem scaled_uniform (hs : EdgeEstimate 1) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F → EdgeActual n Q F := by
  filter_upwards [edge_at hs,inv_limit half_pos 25,eventually_ge_atTop 1]
    with Q he hQ hq
  have hh : (0:ℝ) < 1/Q := by positivity
  filter_upwards [he,discard_small hq 1 1 hh,discard_small hq 2 2 hh,eventually_ge_atTop 1]
    with n hn h₁ h₂ hp F ht d j hd f g hf hg hs
  exact (scaled_rating hd hp hq ht (hn F ht) hf hg hs h₁ h₂).trans hQ

end Pattern.Degree.Assembly
end
end FFSum

end FFEdgeActual

section FFEdgeTransfer

namespace FFSum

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


theorem scalar_local (hf : ScalarBound f) (d : ℕ) :
    LocalSmall d (scalar (normDeg d) f) := by
  intro S hs
  rw [scalar,abs_mul,show |sign S| = 1 by simp [sign,abs_pow],one_mul]
  exact hf _ hs

theorem scalar_short (he : EdgeBand f g) (d j : ℕ) :
    Short d j (scalar (normDeg d) f) (scalar (normDeg j) g) := by
  intro S T hS hT hs ht
  have hp := he _ hS _ hT (right_ne_zero_of_mul hs) (right_ne_zero_of_mul ht)
  obtain ⟨hx,hy⟩ := max_le_iff.mp hp.2.1
  exact ⟨hx.trans (by norm_num),hy.trans (by norm_num)⟩

theorem combine_halves {s r : ℝ} (hs : |s| ≤ rowError/2)
    (hr : |r| ≤ rowError/2) : |s-r| ≤ rowError :=
  (abs_sub s r).trans ((add_le_add hs hr).trans_eq (by ring))

theorem edge_transfer (he : EdgeEstimate 1) (hm : ModelEstimate) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F → ∀ o, Edge o Q n F := by
  filter_upwards [scaled_uniform he,hm 1,inv_limit half_pos 1,eventually_ge_atTop 1]
    with Q ha hb hc hd
  filter_upwards [ha,hb,eventually_ge_atTop 2] with n h₁ h₂ hn F hf o f g hp hq hs
  rw [signed_oriented]
  have hh := goal_of o n
  exact combine_halves (h₁ F hf _ _ hh f g hp hq hs)
    ((small_both hn hh h₂ hd (scalar_local hp _) (scalar_local hq _)
      (scalar_short hs _ _)).trans hc)

end Pattern.Degree.Assembly
end
end FFSum

end FFEdgeTransfer

section FFDirectTransfer

namespace FFSum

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


theorem Control.direct_cell (p : Control Q n K) (hh : Goal n d j) (hf : monicAt n F)
    (ho : OriginAt Q n K F) (hv : v ≤ d) (hu : u ≤ j)
    (ha : ∀ S, |a S| ≤ 1) (hb : ∀ S, |b S| ≤ 1) (hs : DirectBand d j a b) :
    |layer Q n d j F (twist F a) (twist F b) v u| ≤ fee Q n K v u := by
  by_cases hn : v ≠ 0 ∨ u ≠ 0
  · exact p.nonempty_cell hh hf hv hu hn ha hb hs
  · push Not at hn
    rw [hn.1,hn.2,twist_sep,twist_sep]
    exact null_bound hh (by have := p.nPos; omega) hf ho (coeff_unit ha) (coeff_unit hb)

theorem Control.direct_major (p : Control Q n K) (hh : Goal n d j) (hf : monicAt n F)
    (ho : OriginAt Q n K F) (ha : ∀ S, |a S| ≤ 1) (hb : ∀ S, |b S| ≤ 1)
    (hs : DirectBand d j a b) :
    |unitWeight n F * sheet (n/Q) d j F (twist F a) (twist F b)| ≤ 49/(Q:ℝ)^K := by
  rw [layer_total]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (p.charges d j hh))
  refine sum_le_sum fun v hv => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
  exact p.direct_cell hh hf ho (Nat.le_of_lt_succ (mem_range.mp hv))
    (Nat.le_of_lt_succ (mem_range.mp hu)) ha hb hs

theorem Control.direct_actual (p : Control Q n 1) (hh : Goal n d j) (hf : monicAt n F)
    (ho : OriginAt Q n 1 F) (ha : ∀ S, |a S| ≤ 1) (hb : ∀ S, |b S| ≤ 1)
    (hs : DirectBand d j a b) (ht : discard n Q (n/Q) 1 1 ≤ 1/Q) :
    |sampleValue (n/Q) n d j F (signed a) (signed b)| ≤ 50/(Q:ℝ) := by
  obtain ⟨l,h⟩ := adj hh
  have he := (sample_error h hf (twist_lift _ _ _ a) (twist_lift _ _ _ b)
    (twist_bounded ha _ _ _) (twist_bounded hb _ _ _) zero_le_one zero_le_one
    (factor_capacity p.q h.range.2.1) (factor_capacity p.q h.range.2.2.2.1)).trans ht
  exact (add_error (p.direct_major hh hf ho ha hb hs) he).trans_eq (by ring)

theorem direct_transfer (he : OriginEstimate) (hm : ModelEstimate) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F → ∀ o, Direct o Q n F := by
  filter_upwards [control 1,he 1,hm 1,inv_limit half_pos 50,inv_limit half_pos 1,
    eventually_ge_atTop 1] with Q hc hp hq hx hy hQ
  filter_upwards [hc,hp,hq,discard_small hQ 1 1 (by positivity : (0:ℝ) < 1/Q)]
    with n p ho hu ht F hf o a b _ _ ha hb hs
  rw [signed_oriented]
  have hh := goal_of o n
  exact combine_halves ((p.direct_actual hh hf (ho F hf) ha hb hs ht).trans hx)
    ((small_both p.nPos hh hu hQ (local_one _ ha) (local_one _ hb) (direct_short hs)).trans hy)

end Pattern.Degree.Assembly
end
end FFSum

end FFDirectTransfer

section FFTinyFactors

namespace FFSum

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

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}

theorem degree_map (hg : ByDegree G) (S : Finset Poly) (f : Poly ↪ Poly)
    (h : ∀ P : Poly, P.natDegree = (f P).natDegree) :
    G S = G (S.map f) := by
  let e := (Fintype.equivFin (↥S)).symm
  let x : Fin (Fintype.card (↥S)) ↪ Poly :=
    ⟨fun i => (e i).1,fun i j h => e.injective (Subtype.ext h)⟩
  have hx : univ.map x = S := by
    ext P
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact (e i).2
    · intro hp
      obtain ⟨i,hi⟩ := e.surjective ⟨P,hp⟩
      exact ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  have hv := hg _ x (x.trans f) (fun i => h (x i)) univ
  rwa [← Finset.map_map,hx] at hv

theorem degree_insert (hg : ByDegree G) (hp : P ∉ S) (he : E ∉ S)
    (hd : P.natDegree = E.natDegree) :
    G (insert P S) = G (insert E S) := by
  let f := (Equiv.swap P E).toEmbedding
  have hf (Z : Poly) : Z.natDegree = (f Z).natDegree := by
    change _ = (Equiv.swap P E Z).natDegree
    by_cases h₁ : Z=P
    · rw [h₁,Equiv.swap_apply_left,hd]
    by_cases h₂ : Z=E
    · rw [h₂,Equiv.swap_apply_right,hd]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hs : S.map f = S := by
    have ht (Z : Poly) (hz : Z ∈ S) : f Z = Z :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hp (h ▸ hz)) (fun h => he (h ▸ hz))
    ext Z
    rw [Finset.mem_map]
    exact ⟨fun ⟨V,hv,h⟩ => ((ht V hv).symm.trans h) ▸ hv,
      fun hz => ⟨Z,hz,ht Z hz⟩⟩
  rw [degree_map hg _ f hf,Finset.map_insert,hs,show f P = E from Equiv.swap_apply_left P E]

def tiny (d : ℕ) (r : ℝ) (S : Finset Poly) := S.filter fun P => normDeg d P < r

def share (d : ℕ) (r : ℝ) (G : Test Poly) (v : ℕ) (X : Poly) : ℝ :=
  if h : ∃ P : Poly, P.natDegree=v ∧ P ∉ factors X then
    G (insert h.choose (factors X)) / ((tiny d r (factors X)).card+1:ℝ)
  else 0

theorem share_eq (d : ℕ) (r : ℝ) (hg : ByDegree G) (he : E ∉ factors X) :
    share d r G E.natDegree X =
      G (insert E (factors X)) / ((tiny d r (factors X)).card+1:ℝ) := by
  have h : ∃ P : Poly, P.natDegree=E.natDegree ∧ P ∉ factors X := ⟨E,rfl,he⟩
  rw [share,dite_eq_left h,degree_insert hg h.choose_spec.2 he h.choose_spec.1]

theorem share_bound (d : ℕ) (r : ℝ) (hg : ∀ S, |G S| ≤ 1) (v : ℕ) :
    Unit (share d r G v) := by
  intro X
  unfold share
  split
  · rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < (tiny d r (factors X)).card+1)]
    exact div_le_one_of_le₀ ((hg _).trans (by simp)) (by positivity)
  · norm_num

end Pattern.Degree.Assembly
end
end FFSum

end FFTinyFactors

section FFPluck

namespace FFSum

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

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}


def primeCut (d : ℕ) (r : ℝ) (E : Poly) : ℝ :=
  if Irreducible E ∧ normDeg d E < r then 1 else 0

def pluck (F : Poly) (d : ℕ) (r : ℝ) (G : Test Poly) : Kernel :=
  fun E X => sep F (primeCut d r) (share d r G E.natDegree) E X

theorem cut_unit (d : ℕ) (r : ℝ) : Unit (primeCut d r) := by
  intro E
  unfold primeCut
  split <;> norm_num

theorem sep_le (hc : Unit c) (hw : Unit W) (E X F : Poly) : |sep F c W E X| ≤ 1 := by
  rw [sep,abs_mul]
  split
  · exact (mul_le_of_le_one_left (abs_nonneg _) (hc E)).trans (hw X)
  · norm_num

theorem pluck_bounded (hg : ∀ S, |G S| ≤ 1) (y d : ℕ) (F : Poly) (r : ℝ) :
    Bounded y d (pluck F d r G) 1 :=
  fun E _ X _ => sep_le (cut_unit d r) (share_bound d r hg _) E X F

theorem valid_divisor (hz : Z ∈ modelSet y d) (hc : IsCoprime F Z)
    (he : E.Monic) (hd : E ∣ Z) : E ∈ validSet y E.natDegree F := by
  obtain ⟨X,rfl⟩ := hd
  have hx := he.of_mul_monic_left (mem_modelSet.mp hz).1
  exact mem_filter.mpr ⟨(pair_info (mem_pairs.mpr ⟨he,hx,hz⟩)).2.1,
    (hc.of_isCoprime_of_dvd_right (dvd_mul_right E X)).symm⟩

theorem factor_prime (he : E.Monic) (hi : Irreducible E) : factors E = {E} := by
  rw [factors,normalizedFactors_irreducible hi,he.normalize_eq_self]
  simp

theorem pluck_share (hz : E*X ∈ modelSet y d) (hc : IsCoprime F (E*X))
    (hg : ByDegree G) (he : E.Monic) (hi : Irreducible E) (hr : normDeg d E < r) :
    pluck F d r G E X =
      G (factors (E*X)) / ((tiny d r (factors (E*X))).card:ℝ) := by
  have hv := valid_divisor hz hc he (dvd_mul_right E X)
  have hx := he.of_mul_monic_left (mem_modelSet.mp hz).1
  have ht := (pair_info (mem_pairs.mpr ⟨he,hx,hz⟩)).2.2.2
  have hl : E ∉ factors X := disjoint_left.mp ht (by rw [factor_prime he hi];simp)
  have heq : factors (E*X) = insert E (factors X) := by
    rw [factors_mul he hx,factor_prime he hi,singleton_union]
  have hh : tiny d r (factors (E*X)) = insert E (tiny d r (factors X)) := by
    rw [heq,tiny,tiny,filter_insert,ite_eq_left hr]
  rw [pluck,sep_valid hv,primeCut,ite_eq_left ⟨hi,hr⟩,one_mul,share_eq d r hg hl,
    hh,card_insert_of_notMem (show E ∉ tiny d r (factors X) from fun h => hl (mem_filter.mp h).1),Nat.cast_add,Nat.cast_one,heq]

theorem tiny_sum (d : ℕ) (r : ℝ) (G : Test Poly) (S : Finset Poly) :
    (∑ _ ∈ tiny d r S, G S / ((tiny d r S).card : ℝ)) =
      deleted (normDeg d) r G S := by
  rw [deleted,sum_const,nsmul_eq_mul]
  split
  next hl =>
    have hh : tiny d r S = ∅ := eq_empty_iff_forall_notMem.mpr fun E he =>
      (not_lt_of_ge (hl _ (mem_filter.mp he).1)) (mem_filter.mp he).2
    rw [hh,card_empty,Nat.cast_zero,zero_mul]
  next hl =>
    have hp : (tiny d r S).Nonempty := by
      unfold Large at hl
      push Not at hl
      obtain ⟨E,he,ht⟩ := hl
      exact ⟨E,mem_filter.mpr ⟨he,ht⟩⟩
    have h₁ : ((tiny d r S).card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hp).ne'
    field_simp

end Pattern.Degree.Assembly
end
end FFSum

end FFPluck

section FFPluckLift

namespace FFSum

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

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}


theorem pluck_lift (hg : ByDegree G) (y d : ℕ) (F : Poly) (r : ℝ) :
    Represents y d F (deleted (normDeg d) r G) (pluck F d r G) := by
  intro Z hz hc
  have hm := (mem_modelSet.mp hz).1
  have hs : tiny d r (factors Z) ⊆ (roughBox y d).filter (· ∣ Z) := by
    intro E he
    obtain ⟨hE,_,hd⟩ := (mem_factors hm.ne_zero).mp (mem_filter.mp he).1
    exact mem_filter.mpr ⟨divisor_box (mem_filter.mp hz).1 hE hd,hd⟩
  rw [lift,← tiny_sum]
  rw [← sum_subset hs (fun E he hn => by
    have he' := (mem_roughBox.mp (mem_filter.mp he).1).2.1
    have hd := (mem_filter.mp he).2
    have hp : ¬ (Irreducible E ∧ normDeg d E < r) :=
      fun h => hn (mem_filter.mpr ⟨(mem_factors hm.ne_zero).mpr ⟨he',h.1,hd⟩,h.2⟩)
    rw [pluck,sep_valid (valid_divisor hz hc he' hd),primeCut,ite_eq_right hp,zero_mul])]
  refine sum_congr rfl fun E he => ?_
  obtain ⟨he₀,hr⟩ := mem_filter.mp he
  obtain ⟨hE,hi,⟨X,rfl⟩⟩ := (mem_factors hm.ne_zero).mp he₀
  rw [mul_divByMonic_cancel_left X hE]
  exact pluck_share hz hc hg hE hi hr

theorem pluck_cell (Q n d j : ℕ) (F : Poly) (r : ℝ) (G b : Test Poly) (v u : ℕ) :
    layer Q n d j F (pluck F d r G) (twist F b) v u =
    layer Q n d j F (sep F (primeCut d r) (share d r G v)) (sep F (coeff b) μ) v u := by
  rw [layer,layer,twist_sep]
  refine congrArg (unitWeight n F * ·) ?_
  unfold cell
  refine sum_congr rfl fun E he => ?_
  have hs := (mem_monics.mp (mem_filter.mp he).1).2
  simp only [pluck,hs]

def EraseBand (j : ℕ) (r : ℝ) (b : Test Poly) : Prop :=
  ∀ S, b S ≠ 0 → 3*r+margin ≤ 1+mass (normDeg j) S ∧
    r+2*mass (normDeg j) S+margin ≤ 1

theorem hit_degree (h₀ : layer Q n d j F (pluck F d r G) (twist F b) v u ≠ 0) :
    ∃ E ∈ validSet (n/Q) v F, ∃ J ∈ validSet (n/Q) u F,
      n/Q < v ∧ (v/(d:ℝ)) < r ∧ b (factors J) ≠ 0 := by
  rw [pluck_cell] at h₀
  obtain ⟨E,he,J,hj,h₁,h₂⟩ := layer_hit h₀
  refine ⟨E,he,J,hj,?_⟩
  obtain ⟨hm,hd⟩ := (mem_valid.mp he).1
  unfold primeCut at h₁
  split at h₁
  next h =>
    exact ⟨valid_min he (by rw [← hd];exact prime_deg_pos hm h.1),
      by rw [← hd];exact h.2,coeff_ne h₂⟩
  · contradiction

end Pattern.Degree.Assembly
end
end FFSum

end FFPluckLift

section FFCutGrowth

namespace FFSum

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

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}

variable {Γ : Pairing Poly Poly} {Z₀ ε : ℝ} {C : ℕ} {o : Bool}

theorem moment_bound (hh : Dominates Γ) (hp : Γ (colors C) (colors C) ≤ Z₀)
    (ha : Growth C L a) (hb : Growth C M b) (hl : 0 ≤ L) (hm : 0 ≤ M) :
    |Γ a b| ≤ L*M*Z₀ := by
  have hs := hh (F := L • colors C) (G := M • colors C) ha hb
  rw [map_smul Γ,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hl hm))

theorem deleted_growth (ha : Growth C L a) (d : ℕ) (r : ℝ) :
    Growth C L (deleted (normDeg d) r a) := by
  intro S
  unfold deleted
  split
  · rw [abs_zero];exact (abs_nonneg _).trans (ha S)
  · exact ha S

def clip (Z₀ : ℝ) (a : Test Poly) : Test Poly := fun S =>
  if |a S| ≤ Z₀ then a S else 0

def shrink (Z₀ : ℝ) (a : Test Poly) : Test Poly := fun S => clip Z₀ a S / Z₀

theorem shrink_degree (ha : ByDegree a) (Z₀ : ℝ) : ByDegree (shrink Z₀ a) :=
  ha.comp (fun t => (if |t| ≤ Z₀ then t else 0) / Z₀)

theorem shrink_le (hz : 0 < Z₀) (a : Test Poly) (S : Finset Poly) :
    |shrink Z₀ a S| ≤ 1 := by
  rw [shrink,abs_div,abs_of_pos hz,div_le_iff₀ hz,one_mul,clip]
  split
  · assumption
  · simpa using hz.le

theorem shrink_band (hs : EraseBand j r b) (Z₀ : ℝ) : EraseBand j r (shrink Z₀ b) :=
  fun S h => hs S (by intro he;apply h;simp [shrink,clip,he])

theorem clip_growth (ha : Growth C L a) (Z₀ : ℝ) : Growth C L (clip Z₀ a) := by
  intro S
  unfold clip
  split
  · exact ha S
  · rw [abs_zero]; exact (abs_nonneg _).trans (ha S)

theorem clip_error (ha : Growth C L a) (hz : 0 < Z₀) :
    Growth (C^2) (L^2/Z₀) (a - clip Z₀ a) := by
  intro S
  rw [Pi.sub_apply,clip]
  split
  · rw [sub_self,abs_zero];unfold colors; positivity
  next ht =>
    rw [sub_zero,div_mul_eq_mul_div,le_div_iff₀ hz]
    calc
      _ ≤ |a S| * |a S| := mul_le_mul_of_nonneg_left (le_of_not_ge ht) (abs_nonneg _)
      _ ≤ L * colors C S * (L * colors C S) :=
        mul_self_le_mul_self (abs_nonneg _) (ha S)
      _ = _ := by rw [← sq,mul_pow,colors,colors,Nat.cast_pow,← pow_mul,← pow_mul,mul_comm S.card]

theorem clip_scale (hz : 0 < Z₀) (a : Test Poly) :
    clip Z₀ a = Z₀ • shrink Z₀ a := by
  ext S
  rw [Pi.smul_apply,smul_eq_mul,shrink,mul_div_cancel₀ _ hz.ne']

end Pattern.Degree.Assembly
end
end FFSum

end FFCutGrowth
