import Conjectures.Goldbach.FfsumMass.FFRowParameters
import Conjectures.Goldbach.FfsumMass.PatternHalfShift
import Conjectures.Goldbach.FfsumMass.FFUnitWindows
import Conjectures.Goldbach.FfsumMass.PatternPolyTail
import Conjectures.Goldbach.FfsumMass.PatternSignedRows
import Conjectures.Goldbach.FfsumMass.FFBoxMeasure
import Conjectures.Goldbach.FfsumMass.PatternEdgeLaw

section FFPairGrid

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {j i H U : ℕ} {W : Poly → ℂ}

variable {I : Poly} {o : ℕ} {ε : ℝ}

open SuperPolyChar2.Part52JointBinBound


def column (B : Finset (Poly × Poly)) (v : ℕ) (J : Poly) :=
  (monics v).filter fun E => (E,J) ∈ B

def line (B : Finset (Poly × Poly)) (u : ℕ) (E : Poly) :=
  (monics u).filter fun J => (E,J) ∈ B

theorem grid_sum {B : Finset (Poly × Poly)} (hs : B ⊆ monics v ×ˢ monics u)
    (g : Poly × Poly → ℝ) :
    ∑ i ∈ B, g i = ∑ E ∈ monics v, ∑ J ∈ line B u E, g (E,J) := by
  have he : (monics v ×ˢ monics u).filter (fun i => i ∈ B) = B := by
    ext i
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => hs h)
  conv => lhs; rw [← he]
  rw [sum_filter,sum_product]
  simp only [line,sum_filter]

theorem column_sum {B : Finset (Poly × Poly)} (hs : B ⊆ monics v ×ˢ monics u)
    (g : Poly × Poly → ℝ) :
    ∑ i ∈ B, g i = ∑ J ∈ monics u, ∑ E ∈ column B v J, g (E,J) := by
  rw [grid_sum hs]
  simp only [column,line,sum_filter]
  rw [sum_comm]

theorem column_estimate {B : Finset (Poly × Poly)} (hs : B ⊆ monics v ×ˢ monics u)
    (g : Poly × Poly → ℝ) {X Y : ℝ} (hy : 0 ≤ Y)
    (hg : ∀ J ∈ monics u, (column B v J).Nonempty →
      ∑ E ∈ column B v J, g (E,J) ≤ (column B v J).card * X + Y) :
    ∑ i ∈ B, g i ≤ B.card * X + 3^u * Y := by
  have hx (C : Finset (Poly × Poly)) : (C.card:ℝ) * X = ∑ _ ∈ C, X := by
    rw [sum_const,nsmul_eq_mul]
  rw [hx,column_sum hs,column_sum hs]
  have hy' : (3:ℝ)^u * Y = ∑ _ ∈ monics u, Y := by
    rw [sum_const,nsmul_eq_mul,card_monics];push_cast;rfl
  rw [hy',← sum_add_distrib]
  refine sum_le_sum fun J hj => ?_
  rw [sum_const,nsmul_eq_mul]
  rcases (column B v J).eq_empty_or_nonempty with he|he
  · simp [he,hy]
  exact hg J hj he

theorem line_estimate {B : Finset (Poly × Poly)} (hs : B ⊆ monics v ×ˢ monics u)
    (g : Poly × Poly → ℝ) (hg : ∀ i ∈ B, g i ≤ 3^m)
    (hb : ∀ E ∈ monics v, (line B u E).Nonempty →
      (line B u E).card * 3^b ≤ 3^u) :
    ∑ i ∈ B, g i ≤ (3:ℝ)^(m+v+u) * (1/3^b) := by
  rw [grid_sum hs]
  have hw : (3:ℝ)^(m+v+u) * (1/3^b) = ∑ _ ∈ monics v, 3^u/3^b*3^m := by
    rw [sum_const,nsmul_eq_mul,card_monics,pow_add,pow_add]
    push_cast
    ring
  rw [hw]
  refine sum_le_sum fun E he => ?_
  rcases (line B u E).eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]
    positivity
  have hc : ((line B u E).card:ℝ) ≤ 3^u/3^b := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hb E he h
  refine (sum_le_sum (fun J hj => hg (E,J) (mem_filter.mp hj).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)


end Pick

end
end FFSum

end FFPairGrid

section FFRowTheory

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {j i H U : ℕ} {W : Poly → ℂ}

variable {I : Poly} {o : ℕ} {ε : ℝ}

open SuperPolyChar2.Part52JointBinBound

variable {f : ℕ} {η τ : ℝ} {B : Finset (Poly × Poly)}
    {Y Z : Poly × Poly → Poly} {w : Poly → Poly → ℂ} {ξ : Poly × Poly → Frequency}

structure Valid (E J F X Y : Poly) (u v e h y : ℕ) : Prop where
  left : monicAt v E
  right : monicAt u J
  first : monicAt e X
  second : monicAt h Y
  eqn : E*X+J*Y=F
  sqE : Squarefree E
  sqJ : Squarefree J
  re : rough y E
  rj : rough y J
  invE : IsCoprime E F
  invJ : IsCoprime J F
  sep : IsCoprime E J

def onPair (F : Poly) (Y Z : Poly × Poly → Poly) (m y : ℕ) (w : Poly → Poly → ℂ)
    (ξ : Poly × Poly → Frequency) (i : Poly × Poly) : ℝ :=
  realRow i.1 i.2 F (Y i) (Z i) m y (w i.2) (ξ i)

def Estimate (u v m e h y f : ℕ) (η τ : ℝ) : Prop :=
  ∀ {F : Poly}, F ≠ 0 → F.natDegree = f →
  ∀ {B : Finset (Poly × Poly)} {Y Z : Poly × Poly → Poly},
    (∀ i ∈ B, Valid i.1 i.2 F (Y i) (Z i) u v e h y) →
    ∀ {w : Poly → Poly → ℂ}, (∀ J X, ‖w J X‖ ≤ 1) → ∀ ξ,
    ∑ i ∈ B, onPair F Y Z m y w ξ i ≤
      B.card * (3^m * avoid y F * η) + 3^(m+v+u) * τ

theorem realRow_le (F E J X Y : Poly) (m y : ℕ) (hW : ∀ X, ‖W X‖ ≤ 1) (f : Frequency) :
    realRow E J F X Y m y W f ≤ 3^m := by
  unfold realRow correlation
  have he : (3:ℝ)^m = ∑ _ ∈ vectors m, (1:ℝ) := by simp [card_vectors]
  refine (norm_sum_le _ _).trans ?_
  rw [he]
  refine sum_le_sum fun x _ => ?_
  simp only [norm_mul,phase_norm,mul_one,Trunc.pass]
  split
  · simpa using sign_bound hW E J X Y x
  · simp

theorem valid_grid (hb : ∀ i ∈ B, Valid i.1 i.2 F (Y i) (Z i) u v e h y) :
    B ⊆ monics v ×ˢ monics u := by
  intro i hi
  exact mem_product.mpr ⟨mem_monics.mpr (hb i hi).left,mem_monics.mpr (hb i hi).right⟩

theorem valid_bundle (hn : F ≠ 0) (h₁ : u+m ≤ e) (h₂ : v+m ≤ h) (h₃ : e ≤ u+m+1)
    (hb : ∀ E ∈ S, Valid E J F (A E) (C E) u v e h y) (hs : S.Nonempty) :
    Bundle S A C J F u v m e h y := by
  obtain ⟨o,ho⟩ := hs
  have h := hb o ho
  exact ⟨h.right,h.invJ,h.rj,h.sqJ,hn,h₁,h₂,h₃,
    fun i hi => (hb i hi).left,fun i hi => (hb i hi).re,fun i hi => (hb i hi).sqE,
    fun i hi => (hb i hi).eqn,fun i hi => (hb i hi).first,fun i hi => (hb i hi).second⟩


end Pick

end
end FFSum

end FFRowTheory

section FFRowsKept

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {j i H U : ℕ} {W : Poly → ℂ}

variable {I : Poly} {o : ℕ} {ε : ℝ}

open SuperPolyChar2.Part52JointBinBound

variable {f : ℕ} {η τ : ℝ} {B : Finset (Poly × Poly)}
    {Y Z : Poly × Poly → Poly} {w : Poly → Poly → ℂ} {ξ : Poly × Poly → Frequency}

namespace RowParameters

variable (p : RowParameters D u v m h y f)

theorem regular_column (hn : F ≠ 0) (hf : F.natDegree = f)
    (h₁ : u+m ≤ e) (h₂ : v+m ≤ h) (h₃ : e ≤ u+m+1)
    (hb : ∀ E ∈ S, Valid E J F (A E) (C E) u v e h y) (hs : S.Nonempty)
    (hg : ∀ E ∈ S, J ∉ p.exceptionsFor E F)
    (hW : ∀ X, ‖W X‖ ≤ 1) (ξ : Poly → Frequency) :
    ∑ E ∈ S, realRow E J F (A E) (C E) m y W (ξ E) ≤
      S.card * (3^m * avoid y F * p.scale) + 3^(m+v)*p.leakage := by
  have q := valid_bundle hn h₁ h₂ h₃ hb hs
  have hthick (E) (he : E ∈ S) :
      thick E J (C E) (p.M^3) p.a m p.o p.s D p.multiplier := by
    have he' := hb E he
    exact p.panel.thick he'.left he'.re he'.right he'.rj he'.sep ⟨p.monic.pow _,rfl⟩
      he'.second h₂ p.free p.leading he'.invE he'.eqn (hg E he)
  have hh := q.all_good p.price p.panel p.ctrl p.offset p.lower p.step p.room
    (hf.trans_le p.top) p.free p.multiplier_nonneg hthick
    (fun E he => p.bound E J F (A E) (C E) ((q.roughE E he).mul q.roughJ)) hW ξ
  rw [hf] at hh
  exact hh

theorem retained (hn : F ≠ 0) (hf : F.natDegree=f) (h₁ : u+m ≤ e)
    (h₂ : v+m ≤ h) (h₃ : e ≤ u+m+1)
    (hb : ∀ i ∈ B, Valid i.1 i.2 F (Y i) (Z i) u v e h y)
    (hg : ∀ i ∈ B, i.2 ∉ p.exceptionsFor i.1 F)
    (hw : ∀ J X, ‖w J X‖ ≤ 1) (ξ : Poly × Poly → Frequency) :
    ∑ i ∈ B, onPair F Y Z m y w ξ i ≤
      B.card * (3^m * avoid y F * p.scale) + 3^(m+v+u)*p.leakage := by
  rw [pow_add (3:ℝ) (m+v),mul_comm ((3:ℝ)^(m+v)),mul_assoc ((3:ℝ)^u)]
  refine column_estimate (valid_grid hb) _ (mul_nonneg (by positivity) p.leakage_nonneg) ?_
  intro J _ hs
  exact p.regular_column (A := fun E => Y (E,J)) (C := fun E => Z (E,J))
    hn hf h₁ h₂ h₃ (fun E he => hb (E,J) (mem_filter.mp he).2)
    hs (fun E he => hg (E,J) (mem_filter.mp he).2) (hw J) (fun E => ξ (E,J))

theorem discarded (hb : ∀ i ∈ B, Valid i.1 i.2 F (Y i) (Z i) u v e h y)
    (hg : ∀ i ∈ B, i.2 ∈ p.exceptionsFor i.1 F)
    (hw : ∀ J X, ‖w J X‖ ≤ 1) (ξ : Poly × Poly → Frequency) :
    ∑ i ∈ B, onPair F Y Z m y w ξ i ≤ 3^(m+v+u)*(1/3^(14*p.U)) := by
  refine line_estimate (valid_grid hb) _
    (fun i _ => realRow_le _ _ _ _ _ _ _ (hw i.2) _) ?_
  rintro E _ ⟨J,hJ⟩
  have hq := hb (E,J) (mem_filter.mp hJ).2
  have inc : line B u E ⊆ p.exceptionsFor E F :=
    fun Z hZ => hg (E,Z) (mem_filter.mp hZ).2
  exact (Nat.mul_le_mul_right _ (card_le_card inc)).trans (p.count F hq.left hq.sqE hq.re)

end RowParameters

end Pick

end
end FFSum

end FFRowsKept

section FFFlat

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {j i H U : ℕ} {W : Poly → ℂ}

variable {I : Poly} {o : ℕ} {ε : ℝ}

open SuperPolyChar2.Part52JointBinBound

variable {f : ℕ} {η τ : ℝ} {B : Finset (Poly × Poly)}
    {Y Z : Poly × Poly → Poly} {w : Poly → Poly → ℂ} {ξ : Poly × Poly → Frequency}

def Flat (A B k j : ℕ) (ε : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → ℕ} {s m y c r : ℕ},
    DirectionSize s c A B D → (∑ i, D i) = r → Room m y (s+2*r) c k →
    j < c → ((fixedMod j)^3).natDegree+3 ≤ s+2*r →
    m ≤ s+2*r+3*c → s+2*r+3*c ≤ m+2 →
    ∀ (E J F X Y : Poly) (a : ℕ), rough y (E*J) →
      deviation E J Y ((fixedMod j)^3) a m (m-3*(j+1)) s D (sifted m y F (E*X) (E*J)) ≤
        3^m * avoid y F * (directions s D).card * ε

theorem exists_flat (A B k : ℕ) (hb : 0 < B) (hε : 0 < ε) :
    ∃ j, Flat A B k j ε := by
  obtain ⟨j,hj⟩ := direction_mean A B k hb hε
  refine ⟨j,?_⟩
  intro ι _ _ D s m y c r hd hr hw hc hi hm hl E J F X Y a he
  subst r
  exact hj hd hw he le_rfl hc (fixedMod_universal j) hi hm
    (fun z _ x _ => signal_bound E J Y a z x)
    (signal_stable E J Y a hl)

theorem modes_count (hi : I ≠ 0) (ho : I.natDegree ≤ o) (hm : o ≤ m) :
    (keptModes m I o).card = 3^(m-o+I.natDegree) := by
  have hh := keptModes_card_mul I hm
  rw [shifts_card hi ho] at hh
  refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3^(o-I.natDegree)) ?_
  rw [hh,← pow_add,show m-o+I.natDegree+(o-I.natDegree) = m by omega]


end Pick

end
end FFSum

end FFFlat

section FFEstimate

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {j i H U : ℕ} {W : Poly → ℂ}

variable {I : Poly} {o : ℕ} {ε : ℝ}

open SuperPolyChar2.Part52JointBinBound

variable {f : ℕ} {η τ : ℝ} {B : Finset (Poly × Poly)}
    {Y Z : Poly × Poly → Poly} {w : Poly → Poly → ℂ} {ξ : Poly × Poly → Frequency}

namespace RowParameters

variable (p : RowParameters D u v m h y f)

theorem estimate (h₁ : u+m ≤ e) (h₂ : v+m ≤ h) (h₃ : e ≤ u+m+1)
    (hη : p.scale ≤ η) (hτ : p.leakage+1/3^(14*p.U) ≤ τ) :
    Estimate u v m e h y f η τ := by
  intro F hn hf B Y Z hb w hw ξ
  let P := fun i : Poly × Poly => i.2 ∈ p.exceptionsFor i.1 F
  let S := B.filter (fun i => ¬P i)
  have hs (i) (hi : i ∈ S) := hb i (mem_filter.mp hi).1
  have ht (i) (hi : i ∈ B.filter P) := hb i (mem_filter.mp hi).1
  have hx := p.retained hn hf h₁ h₂ h₃ hs (fun _ hi => (mem_filter.mp hi).2) hw ξ
  have hy := p.discarded ht (fun _ hi => (mem_filter.mp hi).2) hw ξ
  rw [← sum_filter_add_sum_filter_not B P,add_comm]
  refine (add_le_add hx hy).trans ?_
  rw [add_assoc,← mul_add]
  have hv := mul_nonneg (by positivity : 0 ≤ (3:ℝ)^m) (avoid_positive y F).le
  exact add_le_add (mul_le_mul (by exact_mod_cast card_filter_le _ _)
    (mul_le_mul_of_nonneg_left hη hv) (mul_nonneg hv p.scale_nonneg)
    (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left hτ (by positivity))

end RowParameters

end Pick

end
end FFSum

end FFEstimate

section FFParameterRate

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u h e y r s l K c T t n U H Δ : ℕ}

def factorCap (C Q : ℕ) : ℝ := 16*(C:ℝ)*160000*Q

theorem factor_nonneg (C Q : ℕ) : 0 ≤ factorCap C Q := by
  unfold factorCap
  positivity

theorem factor_bound {C : ℕ} (hU : 0 < U) (hn : n ≤ 160000*Q*U)
    (hh : H = C*n) : 16*(H:ℝ)/U ≤ factorCap C Q := by
  rw [div_le_iff₀ (by positivity),hh,Nat.cast_mul,← mul_assoc]
  have hd : (n:ℝ) ≤ 160000*Q*U := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 16*(C:ℝ))).trans_eq
    (by unfold factorCap;ring)

theorem rate_enough (C B : ℕ) (hA : 0 < A) :
    ∀ᶠ Q : ℕ in atTop, factorCap C Q * (rate 2 (Q/(16*A)) + rate 2 (Q/(16*A))) ≤
      1 / (Q:ℝ)^B := by
  have hp : PolyBound (fun Q => (Q:ℝ)^B * (factorCap C Q*2)) :=
    (PolyBound.arg.pow B).mul
      (((PolyBound.const (16*(C:ℝ)*160000)).mul PolyBound.arg).mul (PolyBound.const 2))
  filter_upwards [hp.rate (show 0 < 16*A by positivity) (show (0:ℝ) < 1 by norm_num),
    eventually_ge_atTop 1] with Q h hq
  change (Q:ℝ)^B * (factorCap C Q*2) * rate 2 (Q/(16*A)) ≤ 1 at h
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

theorem coarse (ha : 0 < A) (h : 1 ≤ N/A) : N ≤ 2*A*(N/A) :=
  Pattern.Degree.quotient_range ha h

theorem capacity (hq : 0 < Q) (hy : y=N/Q) (hu : U=y/5000) (hU : 1 ≤ U)
    (hn : n ≤ 8*N) : n ≤ 160000*Q*U := by
  subst U y
  have ho : 1 ≤ N/Q := by omega
  have hr := (coarse hq ho).trans (Nat.mul_le_mul_left _ (coarse (by decide : 0 < 5000) hU))
  exact hn.trans ((Nat.mul_le_mul_left 8 hr).trans_eq (by ring))


end Pick

end
end FFSum

end FFParameterRate

section FFRootScale

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u h e y r s l K c T t n U H Δ : ℕ}

def fourth (N : ℕ) := Nat.sqrt (Nat.sqrt N)

def testDepth (b : ℕ) := 5*(b+42*(4*b))

def smallDepth (K b : ℕ) := b*2^(K+K+2)

theorem fourth_top : Tendsto fourth atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop ((M^2)^2)] with N hn
  exact Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr hn)

theorem fourth_bound (hn : 1 ≤ N) : N ≤ 16*(fourth N)^4 := by
  have hb : 1 ≤ fourth N :=
    Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr (by simpa using hn))
  have h : Nat.sqrt N+1 ≤ (2*fourth N)^2 :=
    (Nat.lt_succ_sqrt' (Nat.sqrt N)).trans_le
      (Nat.pow_le_pow_left (show fourth N+1 ≤ 2*fourth N by omega) _)
  exact ((Nat.lt_succ_sqrt' N).le.trans (Nat.pow_le_pow_left h _)).trans_eq (by ring)

theorem fourth_small (C : ℕ) :
    ∀ᶠ N : ℕ in atTop, C*fourth N^2 ≤ N := by
  filter_upwards [fourth_top.eventually (eventually_ge_atTop C)] with N hn
  have hb : C ≤ fourth N := hn
  have hs := Nat.sqrt_le' (Nat.sqrt N)
  have hb' : C ≤ Nat.sqrt N := hb.trans (Nat.sqrt_le_self _)
  exact (Nat.mul_le_mul hb' hs).trans (Nat.sqrt_le _)

theorem fourth_negligible (C : ℕ) (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop, C*fourth N^2 ≤ N/A := by
  filter_upwards [fourth_small (C*A)] with N hn
  rw [Nat.le_div_iff_mul_le hA]
  exact (show C*fourth N^2*A = C*A*fourth N^2 by ring).trans_le hn

theorem fourth_depth (K : ℕ) (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop,
      4*testDepth (fourth N) ≤ Nat.sqrt N ∧
      5*testDepth (fourth N)+fourth N*smallDepth K (fourth N) ≤ N/A := by
  filter_upwards [fourth_top.eventually (eventually_ge_atTop 3380),
    fourth_negligible (4225 + 2^(K+K+2)) hA] with N hn hb
  set b := fourth N
  have hn' : 3380 ≤ b := hn
  have hv : b^2 ≤ Nat.sqrt N := Nat.sqrt_le' _
  have hs : 3380*b ≤ b^2 := by rw [sq];exact Nat.mul_le_mul_right b hn'
  constructor
  · unfold testDepth
    omega
  · apply le_trans _ hb
    rw [add_mul]
    exact add_le_add (by unfold testDepth;omega)
      (le_of_eq (by unfold smallDepth;ring))

theorem fourth_exp (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop, C*N^d ≤ 3^fourth N := by
  filter_upwards [fourth_top.eventually (exp_eventually (C*16^d) (4*d)),
    eventually_ge_atTop 1] with N hn hp
  refine (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (fourth_bound hp) d)).trans ?_
  rw [mul_pow,← mul_assoc,← pow_mul]
  exact hn


end Pick

end
end FFSum

end FFRootScale

section FFRowLengths

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u h e y r s l K c T t n U H Δ : ℕ}

structure Region (N A u v m e h f : ℕ) : Prop where
  target : f ≤ N
  exterior : v ≤ N
  free : m ≤ N
  left : u+m ≤ e
  left' : e ≤ u+m+1
  right : v+m ≤ h
  right' : h ≤ v+m+1
  separated : u+Nat.sqrt N ≤ v
  space : 2*(v-u)+100*(N/A) ≤ m

structure Lengths (N u v m h a Δ s r c d n : ℕ) : Prop where
  offset : u+Δ=v
  prime : 3*a ≤ s
  prime' : s ≤ 3*a+2
  slots : r = Δ+a
  lower : m ≤ s+2*r+3*c
  upper : s+2*r+3*c ≤ m+2
  mod : 3 ∣ d
  diff : h+r = v+s+d+1
  total : 2*(v+s)+d=n
  room : 20*a ≤ c
  base : a ≤ d
  max : n ≤ 8*N
  size : c ≤ N
  high : s+2*r+3*a ≤ m
  primeMax : s ≤ N
  slotsMax : r ≤ N

variable {f a : ℕ}

theorem choose_lengths (q : Region N A u v m e h f) (ha : a=N/A) (hl : 1 ≤ a) :
    ∃ s c d n, Lengths N u v m h a (v-u) s (v-u+a) c d n := by
  let r := v-u+a
  let w := h+r-(v+3*a+1)
  let s := 3*a + w % 3
  let c := (m+2-(s+2*r))/3
  let d := h+r-(v+s+1)
  have hq := q.separated
  have hs := q.space
  rw [← ha] at hs
  have h₁ := q.right
  have h₂ := q.right'
  have h₃ := q.exterior
  have h₄ := q.free
  refine ⟨s,c,d,2*(v+s)+d,?_⟩
  have hd : 3 ∣ d := by
    refine ⟨w/3,?_⟩
    dsimp only [d,s,w,r]
    omega
  exact ⟨by omega,by unfold s;omega,by unfold s;omega,rfl,
    by dsimp only [s,c,r];omega,by dsimp only [s,c,r];omega,
    hd,by dsimp only [s,d,r];omega,rfl,by dsimp only [s,c,r];omega,
    by dsimp only [s,d,r];omega,by dsimp only [s,d,r];omega,
    by dsimp only [s,c,r];omega,by dsimp only [s,r];omega,by unfold s;omega,by omega⟩

theorem Lengths.shape (w : Lengths N u v m h a Δ s r c d n)
    (ha : 0 < a) (hb : 0 < b) (hn : 8*N ≤ (4*b)^4) (hn' : 8*N ≤ K*a)
    (hh : 5*testDepth b+b*smallDepth K b ≤ a) (hΔ : 4*testDepth b ≤ Δ)
    {L : ℕ} (hL : L ≤ a) (hm : v+m ≤ h) :
    GroupShape v s r h Δ a (testDepth b) b (smallDepth K b) (4*b) c d n K L := by
  have hl := w.room
  have hu := w.upper
  have hd := w.total
  have hp := w.prime
  have hd' := w.base
  exact ⟨w.mod,w.diff,w.total,w.max.trans hn,by omega,ha,w.max.trans hn',by omega,
    le_rfl,hΔ,by omega,by omega,le_rfl⟩


end Pick

end
end FFSum

end FFRowLengths

section FFPanelCost

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u h e y r s l K c T t n U H Δ : ℕ}

structure PanelCost (A C N U : ℕ) : Prop where
  linear : 4*N ≤ 3^U
  charge : 64*C*N ≤ 3^U
  power : (4*N)^(2*(4*A+3)) ≤ 3^U

theorem panel_low (A C : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {U : ℕ}, fourth N ≤ U → PanelCost A C N U := by
  filter_upwards [fourth_exp 4 1,fourth_exp (64*C) 1,
    fourth_exp (4^(2*(4*A+3))) (2*(4*A+3))] with N h₁ h₂ h₃ U hu
  rw [pow_one] at h₁ h₂
  have he : 3^fourth N ≤ (3:ℕ)^U := Nat.pow_le_pow_right (by decide) hu
  exact ⟨h₁.trans he,h₂.trans he,by rw [mul_pow];exact h₃.trans he⟩

variable {C j i w : ℕ}
theorem panel_powers (h : PanelCost A C N U) (hx : w ≤ 4*N) (hk : k ≤ 2*(4*A+3))
    (hn : 0 < N) : w^k ≤ 3^U :=
  (Nat.pow_le_pow_left hx k).trans ((Nat.pow_le_pow_right (by omega : 0 < 4*N) hk).trans h.power)

theorem panel_fee (h : PanelCost A C N U) (hn : n ≤ 8*N) :
    8*(C*n) ≤ 3^U :=
  (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left C hn)).trans
    ((show 8*(C*(8*N)) = 64*C*N by ring).trans_le h.charge)


end Pick

end
end FFSum

end FFPanelCost

section FFResidueMajor

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u h e y r s l K c T t n U H Δ : ℕ}

def heightLoss (x : ℝ) (N : ℕ) := (120*(N:ℝ) + 3) + ((8*N)*x)^3

def squareLoss (x : ℝ) (N : ℕ) := ((8*(N:ℝ))*x)^8 * (4+16*N)

theorem height_poly (x : ℝ) : PolyBound (heightLoss x) :=
  ((PolyBound.const 120 |>.mul PolyBound.arg).add (PolyBound.const 3)).add
    ((((PolyBound.const 8).mul PolyBound.arg).mul (PolyBound.const x)).pow 3)

theorem square_poly (x : ℝ) : PolyBound (squareLoss x) :=
  ((((PolyBound.const 8).mul PolyBound.arg).mul (PolyBound.const x)).pow 8).mul
    ((PolyBound.const 4).add ((PolyBound.const 16).mul PolyBound.arg))

theorem inverse_mono {a b : ℕ} (h : a ≤ 8*b) :
    (a:ℝ)/euler 1 ≤ 8*b*(euler 1)⁻¹ := by
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (inv_nonneg.mpr (euler_pos _).le)

theorem height_loss {f : ℕ} (hf : f ≤ 8*N) (hv : v ≤ 8*N) (hs : s ≤ 8*N)
    (hr : r ≤ 8*N) (hh : h ≤ 8*N) (hm : m ≤ 8*N) (hT : T ≤ 8*N) (ht : t ≤ 8*N) :
    omitCost f v s r h m T t ≤ heightLoss (euler 1)⁻¹ N := by
  have h₁ : 2*((s:ℝ)+r) ≤ 32*N := by exact_mod_cast (show 2*(s+r) ≤ 32*N by omega)
  have h₂ : (((3*v+2*s+h+r+m+1+(T+1) : ℕ):ℝ) + ((1+2*f:ℕ):ℝ)) ≤ 88*N+3 := by
    exact_mod_cast (show 3*v+2*s+h+r+m+1+(T+1)+(1+2*f) ≤ 88*N+3 by omega)
  have h₃ := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (euler_pos _).le)
    (inverse_mono ht) 3
  unfold omitCost heightLoss
  rw [add_right_comm _ (((t:ℝ)/euler 1)^3),← add_assoc]
  exact add_le_add ((add_le_add h₁ h₂).trans_eq (by ring)) h₃

theorem square_loss (hy : y ≤ 8*N) (hn : n ≤ 8*N) :
    screenCost y*((1+2*(n:ℝ))+3) ≤ squareLoss (euler 1)⁻¹ N := by
  have h₂ : 1+2*(n:ℝ)+3 ≤ 4+16*N :=
    by exact_mod_cast (show 1+2*n+3 ≤ 4+16*N by omega)
  exact mul_le_mul (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (euler_pos _).le)
    (inverse_mono hy) 8) h₂ (by positivity) (Even.pow_nonneg (by decide : Even 8) _)


end Pick

end
end FFSum

end FFResidueMajor

section FFFraction

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u h e y r s l K c T t n U H Δ : ℕ}

theorem fourth_dominates {p : ℕ → ℝ} (hp : PolyBound p) :
    ∀ᶠ N : ℕ in atTop, p N ≤ (3:ℝ)^fourth N := by
  obtain ⟨M,hm,d,hd⟩ := hp
  obtain ⟨C,hC⟩ := exists_nat_gt M
  filter_upwards [fourth_exp C d,eventually_ge_atTop 1] with N h hn
  exact (le_abs_self _).trans ((hd N hn).trans ((mul_le_mul_of_nonneg_right hC.le
    (by positivity)).trans (by exact_mod_cast h)))

theorem fourth_fraction {p : ℕ → ℝ} (hp : PolyBound p) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, p N / 3^fourth N ≤ 1/(N:ℝ)^d/3 := by
  filter_upwards [fourth_dominates (((hp.mul (PolyBound.arg.pow d)).mul (PolyBound.const 3))),
    eventually_ge_atTop 1] with N h hn
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_assoc]
  exact h

theorem fourth_sqrt {p : ℕ → ℝ} (hp : PolyBound p) (C : ℝ) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ p N →
      C * Real.sqrt (p N / 3^fourth N) ≤ 1/(N:ℝ)^d/3 := by
  filter_upwards [fourth_dominates (((PolyBound.const (C^2)).mul hp).mul
    (((PolyBound.arg.pow d).mul (PolyBound.const 3)).pow 2)),eventually_ge_atTop 1] with N h hn
  intro hq
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,div_div,
    div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact h

theorem residue_fractions {p q : ℕ → ℝ} (hp : PolyBound p) (hq : PolyBound q)
    (L V : ℝ) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ q N →
      (L * (p N / 3^fourth N) + V*(L*(3*Real.sqrt (q N / 3^fourth N)))) +
        1/3^fourth N ≤ 1/(N:ℝ)^d := by
  filter_upwards [fourth_fraction ((PolyBound.const L).mul hp) d,
    fourth_sqrt hq (V*L*3) d,fourth_fraction (PolyBound.const 1) d] with N h₁ h₂ h₃
  intro hq'
  rw [← mul_div_assoc,← mul_assoc L,← mul_assoc V,← mul_assoc V]
  exact (add_le_add (add_le_add h₁ (h₂ hq')) h₃).trans_eq (by ring)


end Pick

end
end FFSum

end FFFraction

section FFResidueRate

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u h e y r s l K c T t n U H Δ : ℕ}

theorem residue_decay (L V : ℝ) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {p q : ℝ} {f v s r h m T t y n U : ℕ},
      0 ≤ p → p ≤ L → 0 ≤ q → q ≤ V → fourth N ≤ U →
      f ≤ 8*N → v ≤ 8*N → s ≤ 8*N → r ≤ 8*N → h ≤ 8*N → m ≤ 8*N →
      T ≤ 8*N → t ≤ 8*N → y ≤ 8*N → n ≤ 8*N →
      residueCost f v s r h m T t (fourth N) y n p q + 1/3^(14*U) ≤ 1/(N:ℝ)^d := by
  filter_upwards [residue_fractions (height_poly (euler 1)⁻¹) (square_poly (euler 1)⁻¹)
    L V d] with N hz
  intro p q f v s r h m T t y n U hp hL hq hV hU hf hv hs hr hh hm hT ht hy hn
  have hh' := height_loss hf hv hs hr hh hm hT ht
  have hb := square_loss hy hn
  have hc := screenCost_nonneg y
  have hg := omitCost_nonneg f v s r h m T t
  have hL' := hp.trans hL
  have hV' := hq.trans hV
  have h₀ : 0 ≤ squareLoss (euler 1)⁻¹ N := le_trans (by positivity) hb
  refine le_trans ?_ (hz h₀)
  unfold residueCost packetRate
  have hu : fourth N ≤ 14*U := by omega
  refine add_le_add (add_le_add ?_ ?_) (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hu))
  · exact mul_le_mul hL (div_le_div_of_nonneg_right hh' (by positivity))
      (by positivity) hL'
  · exact mul_le_mul hV (mul_le_mul hL
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right hb (by positivity))) (by norm_num))
      (by positivity) hL') (by positivity) hV'


end Pick

end
end FFSum

end FFResidueRate

section CriticalSpread

/-!
# 自由倍数中的不同次数素因子

令 t 为 N 除以固定正整数 A 的整数部分，目标总次数为 r=Δ+t。
取略大于 2r/t 的槽数，平均次数便在 t/3 与 t/2 附近。
先用公差二的整数等差数列，再把除法余数逐个加到最小的项上，
得到固定区间内互异的素因子次数，且总次数严格等于 r。
-/

open Polynomial Finset
open scoped Classical

namespace FFSum.Critical

noncomputable section

variable {N A Δ r t k : ℕ}

/-- 预留相邻次数之间的一格，用于填入除法余数。 -/
def spread (r k : ℕ) (i : Fin k) : ℕ :=
  r/k+1-k + 2*i.val + if i.val < r % k then 1 else 0

/-- 修正最多相差一，不会破坏严格递增性。 -/
theorem spread_injective (r k : ℕ) : Function.Injective (spread r k) := by
  intro i j h
  apply Fin.ext
  unfold spread at h
  split_ifs at h <;> omega

/-- 向下取整之后将恰好 r 对 k 的余数项增加一。 -/
theorem spread_sum (hk : 0 < k) (hl : k ≤ r/k+1) : ∑ i, spread r k i = r := by
  have hr := Nat.mod_lt r hk
  have he : ((range k).filter fun i => i < r % k) = range (r % k) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    omega
  have h₁ : (∑ i ∈ range k, if i < r % k then 1 else 0 : ℕ) = r % k := by
    rw [sum_boole,he,card_range,Nat.cast_id]
  unfold spread
  rw [Fin.sum_univ_eq_sum_range (fun i => r/k+1-k + 2*i + if i < r % k then 1 else 0)]
  rw [sum_add_distrib,sum_add_distrib,h₁,sum_const,card_range,smul_eq_mul,← mul_sum,
    mul_comm 2,sum_range_id_mul_two,← mul_add,show r/k+1-k+(k-1)=r/k by omega]
  exact Nat.div_add_mod r k

/-- 槽数条件保证上下端点均留在所需区间。 -/
theorem spread_bounds (ht : 0 < t) (hk : 0 < k) (hs : 12*k ≤ t)
    (hl : 2*r < k*t) (hu : k*t ≤ 3*r) :
    k ≤ r/k+1 ∧ ∀ i, t ≤ 4*spread r k i ∧ spread r k i ≤ t := by
  have h₁ : t < 3*(r/k+1) := by
    have hm : r < (r/k+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
    nlinarith only [hm,hu]
  have h₂ : 2*(r/k) < t := by
    have hm := Nat.mul_div_le r k
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
    nlinarith only [hm,hl]
  refine ⟨by omega,fun i => ?_⟩
  unfold spread
  split <;> omega

/-- 给出显式槽数上界并保持次数互异。 -/
theorem spread_exists (ha : 0 < A) (hΔ : Δ ≤ N) (ht : 12*(4*A+3) ≤ N/A) :
    ∃ k ≤ 4*A+3, ∃ D : Fin k → ℕ, Function.Injective D ∧
      (∑ i, D i) = Δ+N/A ∧ ∀ i, N/A ≤ 4*D i ∧ D i ≤ N/A := by
  let t := N/A
  let r := Δ+t
  let k := 2*r/t+1
  have ht' : 0 < t := by unfold t; omega
  have hk : 0 < k := Nat.succ_pos _
  have ht₀ : t ≤ r := Nat.le_add_left _ _
  have hl : 2*r < k*t := (Nat.div_lt_iff_lt_mul ht').mp (Nat.lt_succ_self _)
  have hu : k*t ≤ 3*r := by
    unfold k
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (2*r) t
    omega
  -- N/A 可能有余数，使用 N 小于 A(t+1) 吸收它。
  have hh : N < (t+1)*A := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  have hN : N ≤ 2*A*t := by
    have hAt := Nat.mul_le_mul_left A ht'
    nlinarith only [hh,hAt]
  have hmax : k ≤ 4*A+3 := by
    unfold k
    have hh' : 2*r ≤ (4*A+2)*t := by unfold r; nlinarith only [hN,hΔ]
    exact Nat.succ_le_succ (Nat.div_le_of_le_mul (hh'.trans_eq (mul_comm _ _)))
  obtain ⟨ha',hb'⟩ := spread_bounds ht' hk ((Nat.mul_le_mul_left 12 hmax).trans ht) hl hu
  exact ⟨k,hmax,spread r k,spread_injective _ _,spread_sum hk ha',hb'⟩

end
end FFSum.Critical

end CriticalSpread

section FFRowScale

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u h e y r s l K c T t n U H Δ : ℕ}
variable {f a j : ℕ}


def width (j : ℕ) := 3*(j+1)+1+((fixedMod j)^3).natDegree

def rankFactor (A : ℕ) := 2^(4*A+3)+8*A

structure RowScale (N A Q b k U y a K j : ℕ) : Prop where
  pos : 0 < A
  coarse : a = N/A
  cost : K = 16*A
  index : b = fourth N
  cut : y = N/Q
  count : 0 < Q
  size : U = y/5000
  start : 1 ≤ b
  height : b ≤ U
  width : Pick.width j ≤ U
  sparse : 4*y < a
  sieve : 3+4*(k+2)*y ≤ a
  room : Cost.baseLength K*U ≤ a
  slots : 12*(4*A+3) ≤ a
  depth : 4*testDepth b ≤ Nat.sqrt N
  small : 5*testDepth b + b*smallDepth K b ≤ a
  large : Cost.Large K (160000*Q) U
  panel : PanelCost A (Cost.marginalPrice K) N U

theorem sieve_lengths (ha : 0 < A) (hk : 1 ≤ k) (hk' : k=Q/(16*A)) (hc : Cost.baseLength K ≤ k)
    (hu : U=y/5000) (h₀ : 1 ≤ U) (hy : y=N/Q) (hh : a=N/A) :
    4*y < a ∧ 3+4*(k+2)*y ≤ a ∧ Cost.baseLength K * U ≤ a := by
  have hlo : 16*k*y ≤ a := by
    rw [hh,Nat.le_div_iff_mul_le ha]
    have hm : k*(16*A) ≤ Q := by rw [hk']; exact Nat.div_mul_le_self _ _
    have hx : Q*y ≤ N := by rw [hy];exact Nat.mul_div_le _ _
    exact (show 16*k*y*A=k*(16*A)*y by ring).trans_le
      ((Nat.mul_le_mul_right _ hm).trans hx)
  have hmin : y ≤ k*y := Nat.le_mul_of_pos_left _ hk
  have hmax : Cost.baseLength K * U ≤ k*y := Nat.mul_le_mul hc (by omega)
  rw [mul_assoc] at hlo
  refine ⟨by omega,?_,by omega⟩
  rw [mul_assoc,add_mul]
  omega

theorem scales (ha : 0 < A) (hq : 0 < Q) (hk : 1 ≤ Q/(16*A))
    (hk' : Cost.baseLength (16*A) ≤ Q/(16*A)) (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, RowScale N A Q (fourth N) (Q/(16*A))
      (N/Q/5000) (N/Q) (N/A) (16*A) j := by
  have ht : Tendsto (fun N : ℕ => N/Q/5000) atTop atTop :=
    (div_to_top 5000 (by decide)).comp (div_to_top _ hq)
  filter_upwards [ht.eventually (Cost.eventually_large (16*A) (160000*Q)),
    ht.eventually (eventually_ge_atTop (width j)), (div_to_top _ ha).eventually
      (eventually_ge_atTop (12*(4*A+3))), fourth_top.eventually (eventually_ge_atTop 1),
    fourth_depth (16*A) ha,fourth_negligible 5000 hq,
    panel_low A (Cost.marginalPrice (16*A))] with N hg hw hl hb hs hv hp
  have hb' : 1 ≤ fourth N := hb
  have hh : fourth N ≤ N/Q/5000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 5000)).mpr
    have hx := Nat.le_self_pow (by decide : 2 ≠ 0) (fourth N)
    omega
  obtain ⟨h₁,h₂,h₃⟩ := sieve_lengths ha hk rfl hk' rfl (hb'.trans hh) rfl rfl
  exact ⟨ha,rfl,rfl,rfl,rfl,hq,rfl,hb,hh,hw,h₁,h₂,h₃,hl,hs.1,hs.2,hg,hp hh⟩


end Pick

end
end FFSum

end FFRowScale

section FFRowRoom

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u h e y r s l K c T t n U H Δ : ℕ}
variable {f a j : ℕ}

variable (p : RowScale N A Q b k U y a K j)
    (g : Region N A u v m e h f)
    (w : Lengths N u v m h a Δ s r c d n)

include p

theorem RowScale.cutoff : 5000*U ≤ y := by
  rw [p.size]
  exact Nat.mul_div_le _ _

theorem RowScale.positive : 0 < a := (Nat.zero_le _).trans_lt p.sparse

theorem RowScale.limit : 8*N ≤ K*a := by
  have ha := p.positive
  rw [p.coarse] at ha
  rw [p.cost,p.coarse]
  exact (Nat.mul_le_mul_left 8 (Pick.coarse p.pos ha)).trans_eq (by ring)

theorem RowScale.top : 8*N ≤ (4*b)^4 := by
  have hb := p.start
  rw [p.index] at hb
  have hn : 1 ≤ N := hb.trans ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _))
  rw [p.index,mul_pow]
  exact (Nat.mul_le_mul_left 8 (fourth_bound hn)).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide))

theorem RowScale.Bbound : 1 ≤ b ∧ b ≤ y ∧ y < a := by
  have h₁ := p.cutoff
  have h₂ := p.sparse
  have h₃ := p.height
  exact ⟨p.start,by omega,by omega⟩

include w

omit p in
theorem Lengths.length : 3*a ≤ m :=
  (Nat.le_add_left _ _).trans w.high

theorem RowScale.enough : 3+4*(k+2)*y ≤ m :=
  p.sieve.trans ((show a ≤ 3*a by omega).trans w.length)

theorem RowScale.room_for_sieve : Room m y (s+2*r) c k := by
  obtain ⟨hb,hy,ha⟩ := p.Bbound
  have hl := w.room
  have hw := w.high
  have hp := w.prime
  exact ⟨by omega,p.sieve.trans (by omega),by omega,by omega⟩

theorem RowScale.ctrl : Control m y s r (testDepth b) b (smallDepth K b) (4*b) := by
  obtain ⟨hb,hy,ha⟩ := p.Bbound
  have hs := p.small
  have hh := w.high
  exact ⟨hy,by omega,by omega,le_rfl,Nat.mul_pos hb (by positivity),
    by omega,by omega,by omega⟩

theorem RowScale.size_bound : n ≤ 160000*Q*U :=
  capacity p.count p.cut p.size (p.start.trans p.height) w.max

include g

theorem RowScale.group : GroupShape v s r h Δ a (testDepth b) b (smallDepth K b) (4*b)
    c d n K (3+4*(k+2)*y) := by
  have hv := g.separated
  have hu := w.offset
  exact w.shape p.positive p.start p.top p.limit p.small
    (p.depth.trans (by omega)) p.sieve g.right


end Pick

end
end FFSum

end FFRowRoom

section FFRowLabels

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u h e y r s l K c T t n U H Δ : ℕ}
variable {f a j : ℕ}

variable (p : RowScale N A Q b k U y a K j)
    (g : Region N A u v m e h f)
    (w : Lengths N u v m h a Δ s r c d n)

def freeLength (m j : ℕ) := m-3*(j+1)
def labelLength (h v m j : ℕ) := h-v-freeLength m j

include p

theorem RowScale.ymax : y ≤ N := by rw [p.cut];exact Nat.div_le_self _ _
theorem RowScale.max : a ≤ N := by rw [p.coarse];exact Nat.div_le_self _ _

include w

theorem RowScale.jet : j < c ∧ ((fixedMod j)^3).natDegree+3 ≤ s+2*r := by
  have ht := p.width
  unfold Pick.width at ht
  have hy := p.cutoff
  have ha := p.sparse
  have hr := w.room
  have hp := w.prime
  omega

theorem RowScale.modes :
    (keptModes m ((fixedMod j)^3) (freeLength m j)).card ≤ 3^Pick.width j := by
  have ht := p.width
  unfold Pick.width at ht
  have hy := p.cutoff
  have ha := p.sparse
  have hm := w.length
  unfold freeLength Pick.width
  rw [modes_count (pow_ne_zero _ (fixedMod_monic _).ne_zero) (by omega) (by omega)]
  exact Nat.pow_le_pow_right (by decide) (by omega)

include g

theorem RowScale.label :
    labelLength h v m j+v+freeLength m j=h ∧
      labelLength h v m j+((fixedMod j)^3).natDegree ≤ U := by
  have ht := p.width
  unfold Pick.width at ht
  have hh := g.right
  have hl := g.right'
  have hm := w.length
  have hy := p.cutoff
  have ha := p.sparse
  unfold labelLength freeLength
  omega

theorem RowScale.scope :
    Cost.Scope K (160000*Q) n d (labelLength h v m j) (fixedMod j).natDegree y a U := by
  have hh := w.max.trans p.limit
  have hr := hh.trans (Nat.mul_le_mul_left _ w.base)
  exact ⟨p.size_bound w,hr,hh,by rw [← natDegree_pow];exact (p.label g w).2,
    p.room.trans w.base,p.cutoff⟩

theorem RowScale.supplies {E : Poly} (he : monicAt v E) (hk : Squarefree E) (hr : rough y E) :
    goodSupply E ((fixedMod j)^3) a s h r (labelLength h v m j) (Cost.marginalPrice K*n) U := by
  have hp := w.prime
  have hy := p.sparse
  have hb : 0 < K := by rw [p.cost];exact Nat.mul_pos (by decide) p.pos
  exact Pick.supplies hb p.large (p.scope g w) w.total w.mod (by omega) he hk
    (fixedMod_monic j) hr w.diff


end Pick

end
end FFSum

end FFRowLabels

section FFRowPanel

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u h e y r s l K c T t n U H Δ : ℕ}
variable {f a j : ℕ}

variable (p : RowScale N A Q b k U y a K j)
    (g : Region N A u v m e h f)
    (w : Lengths N u v m h a Δ s r c d n)

include p g w

theorem RowScale.choose_slots :
    ∃ z : ℕ, ∃ D : Fin z → ℕ, DirectionSize s c (4*A+3) (rankFactor A) D ∧
      Panel D u v s r h (labelLength h v m j) ((fixedMod j)^3).natDegree
        (Cost.marginalPrice K*n) U y := by
  have hp := w.prime
  have hq := w.slots
  have hr := w.offset
  have hs := p.sparse
  have ht := p.cutoff
  have ha := p.positive
  have hz := p.max
  have hv := g.exterior
  have hΔ : Δ ≤ N := by omega
  obtain ⟨z,hz',D,hi,he,hd⟩ := spread_exists p.pos hΔ (p.coarse ▸ p.slots)
  have hj := (p.label g w).2
  have hw := w.high
  have hl := g.right
  have hc := w.size
  have hc' := w.primeMax
  have hc'' := p.panel.linear
  have hh : N ≤ 2*A*a := by
    rw [p.coarse] at ha ⊢
    exact Pick.coarse p.pos ha
  have hD (i : Fin z) : a ≤ 4*D i ∧ D i ≤ a := p.coarse.symm ▸ hd i
  refine ⟨z,D,⟨by omega,by simpa using hz',Nat.le_add_right _ _,?_,?_⟩,?_⟩
  · intro i
    have h := hD i
    omega
  · intro i
    have hh' := Nat.mul_le_mul_left (2*A) (hD i).1
    refine hc.trans (hh.trans (hh'.trans ?_))
    rw [show 2*A*(4*D i)=8*A*D i by ring]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · refine ⟨p.large.1,by omega,he.trans ?_,by omega,by omega,by omega,hj,by omega,
        fun i => by have := hD i;omega,fun i => by have := hD i;omega,hi,by omega,
        panel_fee p.panel w.max,by omega,?_,?_⟩
    · rw [hq,p.coarse]
    · apply panel_powers p.panel (by omega) _ (by omega)
      rw [Fintype.card_fin]
      omega
    · apply panel_powers p.panel (by omega) _ (by omega)
      rw [Fintype.card_fin]
      omega


end Pick

end
end FFSum

end FFRowPanel

section FFRowWitness

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u h e y r s l K c T t n U H Δ : ℕ}
variable {f a j : ℕ}

variable (p : RowScale N A Q b k U y a K j)
    (g : Region N A u v m e h f)
    (w : Lengths N u v m h a Δ s r c d n)

variable {z : ℕ} {D : Fin z → ℕ}

def RowScale.params (hd : DirectionSize s c (4*A+3) (rankFactor A) D)
    (q : Panel D u v s r h (labelLength h v m j) ((fixedMod j)^3).natDegree
        (Cost.marginalPrice K*n) U y)
    (hf : Flat (4*A+3) (rankFactor A) k j (rate 2 k))
    (scale : RowScale N A Q b k U y a K j)
    (reg : Region N A u v m e h f)
    (len : Lengths N u v m h a Δ s r c d n) :
    RowParameters D u v m h y f where
  s := s
  r := r
  Δ := Δ
  k := k
  U := U
  H := Cost.marginalPrice K*n
  a := a
  d := d
  K := K
  n := n
  c := c
  b := b
  t := smallDepth K b
  T := testDepth b
  l := 4*b
  o := freeLength m j
  j := labelLength h v m j
  M := fixedMod j
  ε := rate 2 k
  price := scale.group reg len
  panel := q
  ctrl := scale.ctrl len
  offset := len.offset
  lower := scale.start.trans scale.Bbound.2.1
  step := len.upper
  room := scale.enough len
  top := reg.target.trans ((show N ≤ 8*N by omega).trans scale.top)
  free := Nat.sub_le _ _
  leading := (scale.label reg len).1
  monic := fixedMod_monic j
  error := (positive_rate k).le
  supply := fun _ he hk hr => scale.supplies reg len he hk hr
  bound := fun E J F X Y hx => hf hd q.length (scale.room_for_sieve len)
    (scale.jet len).1 (scale.jet len).2 len.lower len.upper E J F X Y a hx

include p w

theorem RowScale.cap : 16*((Cost.marginalPrice K*n:ℕ):ℝ)/U ≤
    factorCap (Cost.marginalPrice K) Q :=
  factor_bound (p.start.trans p.height) (p.size_bound w) rfl

theorem RowScale.power_bound :
    (keptModes m ((fixedMod j)^3) (freeLength m j)).card ≤ (3:ℝ)^Pick.width j := by
  exact_mod_cast p.modes w

include g

theorem RowScale.maximums :
    h ≤ 8*N ∧ testDepth b ≤ 8*N ∧ smallDepth K b ≤ 8*N ∧ s ≤ 8*N ∧ r ≤ 8*N := by
  have hh := g.right'
  have hv := g.exterior
  have hm := g.free
  have hl := p.max
  have hd := p.positive
  have ht := p.small
  have hb := p.start
  have hs := w.primeMax
  have hr := w.slotsMax
  have ht' : smallDepth K b ≤ b*smallDepth K b := Nat.le_mul_of_pos_left _ hb
  omega


end Pick

end
end FFSum

end FFRowWitness

section FFUniformRows

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u h e y r s l K c T t n U H Δ : ℕ}
variable {f a j : ℕ}


theorem row_uniform (A B D : ℕ) (ha : 0 < A) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ {u v m e h f : ℕ},
      Region N A u v m e h f →
      Estimate u v m e h (N/Q) f (1/(Q:ℝ)^B) (1/(N:ℝ)^D) := by
  let K := 16*A
  have hk : 0 < K := by unfold K; positivity
  let C := Cost.marginalPrice K
  filter_upwards [rate_enough C B ha,eventually_ge_atTop 1,
    (div_to_top K hk).eventually (eventually_ge_atTop 1),
    (div_to_top K hk).eventually (eventually_ge_atTop (Cost.baseLength K))]
    with Q hr hq hk₀ hk₁
  have hp : 0 < rankFactor A := by unfold rankFactor; positivity
  obtain ⟨j,hj⟩ := exists_flat (4*A+3) (rankFactor A) (Q/K) hp (positive_rate (Q/K))
  filter_upwards [scales ha hq hk₀ hk₁ j,
    residue_decay (factorCap C Q) ((3:ℝ)^width j) D]
    with N p hl u v m e h f g
  obtain ⟨s,c,d,n,w⟩ := choose_lengths g p.coarse p.positive
  obtain ⟨z,D₀,hd,q⟩ := p.choose_slots g w
  let params := RowScale.params hd q hj p g w
  have hm : params.multiplier ≤ factorCap C Q := p.cap w
  intro F
  refine params.estimate (F := F) (η := 1/(Q:ℝ)^B) (τ := 1/(N:ℝ)^D) g.left g.right g.left' ?_ ?_
  · exact (mul_le_mul_of_nonneg_right hm (add_nonneg
      (positive_rate _).le (positive_rate _).le)).trans hr
  · have hv := g.exterior
    have hf := g.target
    have hy := p.ymax
    have hx := g.free
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := p.maximums g w
    exact hl params.multiplier_nonneg hm (Nat.cast_nonneg _) (p.power_bound w) p.height
      (show f ≤ 8*N by omega) (show v ≤ 8*N by omega) h₃ h₄ h₀
      (show m ≤ 8*N by omega) h₁ h₂ (show N/Q ≤ 8*N by omega) w.max


end Pick

end
end FFSum

end FFUniformRows

section FFLiftFactors

namespace FFSum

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
end FFSum

end FFLiftFactors

section FFTwisted

namespace FFSum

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
end FFSum

end FFTwisted

section FFSheets

namespace FFSum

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
end FFSum

end FFSheets

section FFSampleLift

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}


def discard (n Q y : ℕ) (L M : ℝ) : ℝ :=
  12*(n:ℝ)^2 * (7*(n+1)) * ((2^Q*L)*(2^Q*M)) * tail y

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
end FFSum

end FFSampleLift

section FFEdgeSigns

namespace FFSum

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
end FFSum

end FFEdgeSigns

section FFEdgeScales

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
end FFSum

end FFEdgeScales

section FFRowFrame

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
end FFSum

end FFRowFrame
