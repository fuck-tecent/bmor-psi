import Mathlib

/- Interpolation with divided differences counts simple points of each
auxiliary system. A Vandermonde relation detects the first nonzero
derivative, including the case of a multiple root. -/

section
open Finset Filter Matrix
noncomputable section
namespace KmsFkm.Roots
open MvPolynomial
variable {I J K Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [Field K] [Fintype Y]

omit [Fintype J] in
lemma determinant_degree (m : Matrix I I (MvPolynomial J K)) {d : ℕ}
    (h : ∀ i j, (m i j).totalDegree ≤ d) :
    m.det.totalDegree ≤ Fintype.card I * d := by
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun s _ => ?_
  apply (totalDegree_mul _ _).trans
  have hz (a : ℤ) : (a : MvPolynomial J K).totalDegree = 0 := by
    rw [← map_intCast (C : K →+* MvPolynomial J K) a,totalDegree_C]
  rw [hz,zero_add]
  exact (totalDegree_finsetProd _ _).trans ((sum_le_sum (fun i _ => h (s i) i)).trans_eq
    (by rw [sum_const,card_univ,smul_eq_mul]))

lemma rank_limit (K J : Type) [Field K] [Fintype J] (b : ℕ) :
    Module.finrank K (restrictDegree J K b) ≤ (b+1)^Fintype.card J := by
  classical
  let S : Set (J →₀ ℕ) := {n | ∀ j, n j ≤ b}
  let f : S → J → Fin (b+1) := fun x i => ⟨x.val i,Nat.lt_succ_of_le (x.property i)⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  let _ := Fintype.ofInjective f hf
  change Module.finrank K (restrictSupport K S) ≤ _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport K S)]
  exact (Fintype.card_le_of_injective f hf).trans_eq (by simp)

omit [Fintype J] in
lemma lagrange_independent (b : ℕ) (f : Y → restrictDegree J K b) (x : Y → J → K)
    (hd : ∀ y, aeval (x y) (f y).val ≠ 0)
    (ho : ∀ y z, y ≠ z → aeval (x z) (f y).val = 0) : LinearIndependent K f := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg z => ?_
  let L := (aeval (x z)).toLinearMap.comp (restrictDegree J K b).subtype
  have hu := congrArg L hg
  rw [map_sum,map_zero,sum_eq_single_of_mem z (mem_univ _)] at hu
  · rw [map_smul,smul_eq_mul] at hu
    exact (mul_eq_zero.mp hu).resolve_right (hd z)
  · intro y _ hy
    rw [map_smul,show L (f y) = 0 from ho y z hy,smul_zero]

theorem simple_count (d : ℕ) (m : Y → Matrix I I (MvPolynomial J K)) (x : Y → J → K)
    (h : ∀ y i j, (m y i j).totalDegree ≤ d)
    (hd : ∀ y, ∀ v, (m y).map (aeval (x y)) *ᵥ v = 0 → v = 0)
    (ho : ∀ y z, y ≠ z → ∃ v, v ≠ 0 ∧ (m y).map (aeval (x z)) *ᵥ v = 0) :
    Fintype.card Y ≤ (Fintype.card I * d+1)^Fintype.card J := by
  let b := Fintype.card I * d
  let f : Y → restrictDegree J K b := fun y => ⟨(m y).det,
    restrictTotalDegree_le_restrictDegree J K b
      ((mem_restrictTotalDegree _ _ _).mpr (determinant_degree _ (h y)))⟩
  have he (y z) : aeval (x z) (f y).val = ((m y).map (aeval (x z))).det :=
    RingHom.map_det (aeval (R:=K) (x z)).toRingHom (m y)
  suffices hf : LinearIndependent K f from
    hf.fintype_card_le_finrank.trans (rank_limit K J b)
  apply lagrange_independent _ _ x
  · intro y
    rw [he,ne_eq,← Matrix.exists_mulVec_eq_zero_iff]
    exact fun ⟨v,hv,hm⟩ => hv (hd y v hm)
  · intro y z hn
    rw [he,← Matrix.exists_mulVec_eq_zero_iff]
    exact ho y z hn
end KmsFkm.Roots

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Roots
open MvPolynomial

abbrev Four := Fin 4
abbrev Slots := Four × Bool
abbrev Form (K : Type) [Field K] := MvPolynomial Slots K

variable {K : Type} [Field K]

def pos (y : Four → K) (s : Slots) : K := if s.2 then (y s.1)⁻¹ else y s.1

def slope (n : ℕ) (j : Slots) (x : K) : Form K :=
  ∑ i ∈ range n, X j ^ i * C (x^(n-1-i))

def negPart (n : ℕ) (j : Four) (x : K) : Form K :=
  X (j,true) ^ n - X (j,true) * slope n (j,true) x⁻¹

def rev (n : ℕ) (x : K) : K := x * (x⁻¹) ^ n

lemma slope_deg (n : ℕ) (j : Slots) (x : K) : (slope n j x).totalDegree ≤ n-1 := by
  apply totalDegree_finsetSum_le
  intro i hi
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X_pow,totalDegree_C]
  have := mem_range.mp hi
  omega

lemma negPart_deg (n : ℕ) (j : Four) (x : K) : (negPart n j x).totalDegree ≤ n+1 := by
  apply (totalDegree_sub _ _).trans
  rw [totalDegree_X_pow]
  apply max_le (by omega)
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  have := slope_deg n (j,true) x⁻¹
  omega

lemma slope_eval (n : ℕ) (j : Slots) (x : K) (y : Four → K) :
    aeval (pos y) (slope n j x) = ∑ i ∈ range n, pos y j ^ i * x ^ (n-1-i) := by
  simp [slope]

lemma slope_diff (n : ℕ) (j : Four) (x : K) (y : Four → K) :
    aeval (pos y) (slope n (j,false) x) * (y j - x) = y j ^ n - x ^ n := by
  rw [slope_eval]
  exact geom_sum₂_mul _ _ _

lemma slope_self (n : ℕ) (j : Four) (y : Four → K) :
    aeval (pos y) (slope n (j,false) (y j)) = (n:K) * y j ^ (n-1) := by
  rw [slope_eval]
  exact geom_sum₂_self _ _

lemma negPart_diff (n : ℕ) (j : Four) {x : K} (hx : x ≠ 0) (y : Four → K) (hy : y j ≠ 0) :
    aeval (pos y) (negPart n j x) * (y j - x) = rev n (y j) - rev n x := by
  let u := aeval (pos y) (slope n (j,true) x⁻¹)
  have ht : u * (x⁻¹ - (y j)⁻¹) = (x⁻¹)^n - ((y j)⁻¹)^n := by
    dsimp only [u]
    rw [slope_eval,show pos y (j,true) = (y j)⁻¹ from rfl, geom_sum₂_comm, geom_sum₂_mul]
  have hh : (y j)⁻¹ * (y j - x) = (x⁻¹ - (y j)⁻¹) * x := by field_simp
  rw [negPart,map_sub,map_mul,map_pow,aeval_X,show pos y (j,true) = (y j)⁻¹ from rfl]
  change (((y j)⁻¹)^n - (y j)⁻¹ * u) * (y j - x) = _
  rw [sub_mul,mul_comm ((y j)⁻¹) u, mul_assoc u,hh,← mul_assoc u,ht,rev,rev]
  ring

lemma negPart_self (n : ℕ) (j : Four) (y : Four → K) :
    aeval (pos y) (negPart n j (y j)) = (1-(n:K)) * (y j)⁻¹ ^ n := by
  rw [negPart,map_sub,map_mul,map_pow,aeval_X,slope_eval,
    show pos y (j,true) = (y j)⁻¹ from rfl, geom_sum₂_self]
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ];ring
end KmsFkm.Roots

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Roots
variable {K L : Type} [Field K] [Field L] {k l : ℕ}

def sign (K : Type) [Field K] (i : Four) : K := if i.val < 2 then 1 else -1

lemma sign_ne (i : Four) : sign K i ≠ 0 := by simp [sign]; split <;> simp

lemma map_sign (f : K →+* L) (i : Four) : f (sign K i) = sign L i := by
  simp [sign,apply_ite f]

def signed (x : Four → K) := ∑ i, sign K i * x i

lemma signed_eq (x : Four → K) : signed x = x 0 + x 1 - x 2 - x 3 := by
  rw [signed,Fin.sum_univ_four]
  norm_num [sign]
  ring

def moment (k l : ℕ) (x : Four → K) := signed (fun i => rev (k*l) (x i))

lemma moment_zero (x : Four → K) : moment k 0 x = signed x := by
  simp [moment,rev]

lemma moment_one (x : Four → K) :
    moment k 1 x = signed (fun i => rev k (x i)) := by rw [moment,mul_one]

lemma moment_as (k l : ℕ) (x : Four → K) :
    moment k l x = ∑ i, (sign K i * x i) * (x i ^ k)⁻¹ ^ l := by
  simp only [moment,signed,rev,pow_mul,inv_pow,mul_assoc]

lemma map_moment (f : K →+* L) (k l : ℕ) (x : Four → K) :
    f (moment k l x) = moment k l (f ∘ x) := by
  simp only [moment,signed,rev,map_sum,map_mul,map_sign,map_pow,map_inv₀,Function.comp_apply]

lemma next_moment {x : Four → K} (hx : ∀ i, x i ≠ 0)
    (hi : Function.Injective (fun i => x i ^ k)) (h0 : signed x = 0) :
    ∃ l : Fin 3, moment k l.val x = 0 ∧ moment k (l.val+1) x ≠ 0 := by
  have hv : ¬ ∀ i : Four, moment k i.val x = 0 := by
    intro h
    simp only [moment_as] at h
    have hf : Function.Injective (fun i => (x i ^ k)⁻¹) :=
      fun _ _ he => hi (inv_injective he)
    have hz := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
      (v:=fun i => sign K i * x i) h
    exact mul_ne_zero (sign_ne 0) (hx 0) (congrFun hz 0)
  by_cases h1 : moment k 1 x = 0
  · by_cases h2 : moment k 2 x = 0
    · refine ⟨2,h2,fun h3 => hv ?_⟩
      intro i
      fin_cases i
      · exact (moment_zero x).trans h0
      · exact h1
      · exact h2
      · exact h3
    exact ⟨1,h1,h2⟩
  exact ⟨0,(moment_zero x).trans h0,h1⟩

lemma rev_mul (hk : 1 ≤ k) {x : K} (hx : x ≠ 0) : rev k x * x ^ (k-1) = 1 := by
  rw [rev,mul_comm x,mul_assoc,← pow_succ',Nat.sub_add_cancel hk,inv_pow,inv_mul_cancel₀
    (pow_ne_zero k hx)]

lemma rev_step (k l : ℕ) (x : K) : (x⁻¹)^(k*l) * rev k x = rev (k*(l+1)) x := by
  rw [rev,rev,mul_add,mul_one,pow_add]
  ring
end KmsFkm.Roots

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Roots
open MvPolynomial
variable {K : Type} [Field K] {k l : ℕ}

def diffForm (k : ℕ) (x : Four → K) (i j : Four) : Form K :=
  (if j = i then slope k (i,false) (x i) else 0) -
    (if j = 0 then slope k (0,false) (x 0) else 0)

def gForm (n : ℕ) (x : Four → K) (i : Four) : Form K :=
  C (sign K i) * negPart n i (x i)

def useRow (w : Four → Form K) (y v : Four → K) :=
  ∑ i, aeval (pos y) (w i) * v i

def delta (k : ℕ) (x : Four → K) (i : Four) := x i ^ k - x 0 ^ k

lemma diff_apply (k : ℕ) (x : Four → K) (i : Four) (y v : Four → K) :
    useRow (diffForm k x i) y v =
      aeval (pos y) (slope k (i,false) (x i)) * v i -
      aeval (pos y) (slope k (0,false) (x 0)) * v 0 := by
  simp only [useRow, diffForm, map_sub, apply_ite (aeval (R:=K) (pos y)), map_zero,
    sub_mul, sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

lemma diff_off (k : ℕ) (x y : Four → K) (i : Four) (h : delta k x i = delta k y i) :
    useRow (diffForm k x i) y (y - x) = 0 := by
  rw [diff_apply, Pi.sub_apply, Pi.sub_apply, slope_diff,slope_diff]
  unfold delta at h
  linear_combination -h

lemma g_off {x y : Four → K} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (h : moment k l x = moment k l y) :
    useRow (gForm (k*l) x) y (y - x) = 0 := by
  refine Eq.trans ?_ (sub_eq_zero.mpr h.symm)
  rw [moment,moment,signed,signed,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [gForm,map_mul,aeval_C,Pi.sub_apply,mul_assoc,negPart_diff _ _ (hx i) y (hy i),mul_sub]
  rfl

lemma diff_on {x : Four → K} (hk : (k:K) ≠ 0) (v : Four → K) (i : Four)
    (h : useRow (diffForm k x i) x v = 0) :
    x i ^ (k-1) * v i = x 0 ^ (k-1) * v 0 := by
  rw [diff_apply,slope_self,slope_self,mul_assoc,mul_assoc] at h
  exact mul_left_cancel₀ hk (sub_eq_zero.mp h)

lemma g_on (k l : ℕ) (x v : Four → K) :
    useRow (gForm (k*l) x) x v =
      (1-((k*l:ℕ):K)) * signed (fun i => (x i)⁻¹^(k*l) * v i) := by
  rw [useRow,signed,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [gForm,map_mul,aeval_C,negPart_self,show algebraMap K K (sign K i) = sign K i from rfl]
  ring

lemma g_on_zero (x v : Four → K) : useRow (gForm 0 x) x v = signed v := by
  simpa using g_on 0 0 x v

def jac (k l : ℕ) (crit : Bool) (x : Four → K) : Matrix Four Four (Form K) :=
  Matrix.of ![diffForm k x 1, diffForm k x 2,
    if crit then gForm 0 x else diffForm k x 3,gForm (k*l) x]

lemma diff_degree (k : ℕ) (x : Four → K) (i j : Four) :
    (diffForm k x i j).totalDegree ≤ k := by
  apply (totalDegree_sub _ _).trans
  refine max_le ?_ ?_ <;> split <;>
    first | exact (slope_deg _ _ _).trans (Nat.sub_le _ _) | simp

lemma g_degree (n : ℕ) (x : Four → K) (j : Four) :
    (gForm n x j).totalDegree ≤ n+1 := by
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact negPart_deg _ _ _

lemma jac_degree (hl : l ≤ 2) (crit : Bool) (x : Four → K) (i j : Four) :
    (jac k l crit x i j).totalDegree ≤ 2*k+1 := by
  have hd (i : Four) := (diff_degree k x i j).trans (by omega : k ≤ 2*k+1)
  fin_cases i
  · exact hd 1
  · exact hd 2
  · cases crit
    · exact hd 3
    · exact (g_degree 0 x j).trans (by omega)
  · exact (g_degree (k*l) x j).trans (by nlinarith)
end KmsFkm.Roots

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Roots
open MvPolynomial Matrix
variable {K : Type} [Field K] {k l p : ℕ} {x y : Four → K} {crit : Bool}

structure Candidate (k : ℕ) (crit : Bool) (x : Four → K) : Prop where
  units : ∀ i, x i ≠ 0
  different : Function.Injective (fun i => x i ^ k)
  balance : signed x = 0
  extra : crit = true → moment k 1 x = 0

structure Matching (k : ℕ) (crit : Bool) (x y : Four → K) : Prop where
  first : delta k x 1 = delta k y 1
  next : delta k x 2 = delta k y 2
  last : crit = false → delta k x 3 = delta k y 3

lemma jac_off (hx : Candidate k crit x) (hy : Candidate k crit y) (h : Matching k crit x y)
    (h0 : moment k l x = 0) (h1 : moment k l y = 0) :
    (jac k l crit x).map (aeval (pos y)) *ᵥ (y - x) = 0 := by
  funext i
  fin_cases i
  · exact diff_off k x y 1 h.first
  · exact diff_off k x y 2 h.next
  · cases crit
    · exact diff_off k x y 3 (h.last rfl)
    · exact g_off (k:=1) (l:=0) hx.units hy.units (by
        rw [moment_zero,moment_zero,hx.balance,hy.balance])
  exact g_off hx.units hy.units (h0.trans h1.symm)

lemma scale_from_diff (hk : 1 ≤ k) (hn : (k:K) ≠ 0) (hx : ∀ i, x i ≠ 0)
    (v : Four → K) (i : Four) (h : useRow (diffForm k x i) x v = 0) :
    v i = (x 0^(k-1) * v 0) * rev k (x i) := by
  apply mul_right_cancel₀ (pow_ne_zero (k-1) (hx i))
  rw [mul_assoc,rev_mul hk (hx i),mul_one,mul_comm]
  exact diff_on hn v i h

lemma scale_from_jac (hk : 1 ≤ k) (hn : (k:K) ≠ 0) (hx : Candidate k crit x)
    (v : Four → K) (h : (jac k l crit x).map (aeval (pos x)) *ᵥ v = 0) :
    ∃ s : K, ∀ i, v i = s * rev k (x i) := by
  let s := x 0^(k-1) * v 0
  have h0 : v 0 = s * rev k (x 0) := by
    dsimp [s]
    rw [mul_comm _ (v 0),mul_assoc,mul_comm _ (rev k _),rev_mul hk (hx.units _),mul_one]
  have h1 := scale_from_diff hk hn hx.units v 1 (congrFun h 0)
  have h2 := scale_from_diff hk hn hx.units v 2 (congrFun h 1)
  refine ⟨s,fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  cases crit
  · exact scale_from_diff hk hn hx.units v 3 (congrFun h 2)
  · have ht : useRow (gForm 0 x) x v = 0 := congrFun h 2
    rw [g_on_zero,signed_eq,h0,h1,h2] at ht
    have hu := hx.extra rfl
    rw [moment_one,signed_eq] at hu
    change v 3 = s * rev k (x 3)
    change s * rev k (x 0) + s * rev k (x 1) - s * rev k (x 2) - v 3 = 0 at ht
    linear_combination s * hu - ht

lemma jac_on (hk : 1 ≤ k) (hn : (k:K) ≠ 0) (hl : 1 - ((k*l:ℕ):K) ≠ 0)
    (hx : Candidate k crit x) (hm : moment k (l+1) x ≠ 0)
    (v : Four → K) (h : (jac k l crit x).map (aeval (pos x)) *ᵥ v = 0) : v = 0 := by
  obtain ⟨s,hs⟩ := scale_from_jac hk hn hx v h
  have ht : useRow (gForm (k*l) x) x v = 0 := congrFun h 3
  rw [g_on] at ht
  have hu := (mul_eq_zero.mp ht).resolve_left hl
  have hz : s * moment k (l+1) x = 0 := by
    refine Eq.trans ?_ hu
    rw [moment,signed,signed,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hs i,← rev_step]
    ring
  have := (mul_eq_zero.mp hz).resolve_right hm
  exact funext fun i => by rw [hs,this,zero_mul];rfl

lemma characteristic [CharP K p] (hk : 2 ≤ k) (hp : 2*k < p) (hl : l ≤ 2) :
    (k:K) ≠ 0 ∧ 1 - ((k*l:ℕ):K) ≠ 0 := by
  constructor
  · rw [ne_eq,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  by_cases hz : l = 0
  · simp [hz]
  have ht : 1 < k*l := hk.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz))
  have hn : ((k*l-1:ℕ):K) ≠ 0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) ((Nat.sub_le _ _).trans_lt
      ((Nat.mul_le_mul_left k hl).trans_lt (by rwa [Nat.mul_comm])))
  rw [Nat.cast_sub ht.le, Nat.cast_one] at hn
  exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hn))
end KmsFkm.Roots

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Roots
variable {K Y : Type} [Field K] [Fintype Y] {k p : ℕ} {crit : Bool}

def pieceBound (k : ℕ) := (Fintype.card Four * (2*k+1)+1) ^ Fintype.card Slots

def countBound (k : ℕ) := 3 * pieceBound k

lemma piece_count [CharP K p] (hk : 2 ≤ k) (hp : 2*k < p) (l : Fin 3)
    (x : Y → Four → K) (hinj : Function.Injective x) (hx : ∀ j, Candidate k crit (x j))
    (hh : ∀ i j, Matching k crit (x i) (x j))
    (hl : ∀ j, moment k l.val (x j) = 0 ∧ moment k (l.val+1) (x j) ≠ 0) :
    Fintype.card Y ≤ pieceBound k := by
  have hle : l.val ≤ 2 := by omega
  obtain ⟨hn,hn'⟩ := characteristic (K:=K) hk hp hle
  refine simple_count (2*k+1) (fun j => jac k l.val crit (x j)) (fun j => pos (x j))
    (fun i => jac_degree hle _ _) (fun j => jac_on (by omega) hn hn' (hx j) (hl j).2) ?_
  intro i j hij
  exact ⟨x j - x i,sub_ne_zero.mpr (hinj.ne (Ne.symm hij)),
    jac_off (hx i) (hx j) (hh i j) (hl i).1 (hl j).1⟩

lemma count_by_label {I : Type} [Fintype I] [DecidableEq I] (f : Y → I) (b : ℕ)
    (h : ∀ i, Fintype.card {j // f j = i} ≤ b) :
    Fintype.card Y ≤ Fintype.card I * b := by
  classical
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_sigma]
  exact (sum_le_sum (fun i _ => h i)).trans_eq (by rw [sum_const,card_univ,smul_eq_mul])

theorem count_candidates [CharP K p] (hk : 2 ≤ k) (hp : 2*k < p)
    (x : Y → Four → K) (hinj : Function.Injective x) (hx : ∀ j, Candidate k crit (x j))
    (hh : ∀ i j, Matching k crit (x i) (x j)) :
    Fintype.card Y ≤ countBound k := by
  choose l hl using fun j => next_moment (hx j).units (hx j).different (hx j).balance
  rw [countBound,← Fintype.card_fin 3]
  refine count_by_label l _ fun i => ?_
  exact piece_count (Y:={j // l j = i}) hk hp i (x ∘ Subtype.val) (hinj.comp Subtype.val_injective)
    (fun j => hx j.val) (fun j t => hh j.val t.val) (fun j => by
      simpa only [Function.comp_apply,j.property] using hl j.val)
end KmsFkm.Roots

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Roots
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {I : Type}

lemma common_field {K L : Type} [Field K] [Field L] (f : ZMod p →+* K) (g : ZMod p →+* L) :
    ∃ (E : Type) (_ : Field E) (_ : K →+* E) (_ : L →+* E), True := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  obtain ⟨m,hm⟩ := Ideal.exists_maximal (K ⊗[ZMod p] L)
  let _ := Ideal.Quotient.field m
  let a : K →+* K ⊗[ZMod p] L := (Algebra.TensorProduct.includeLeft (S:=ZMod p)).toRingHom
  let b : L →+* K ⊗[ZMod p] L := Algebra.TensorProduct.includeRight.toRingHom
  exact ⟨_,inferInstance,(Ideal.Quotient.mk m).comp a,(Ideal.Quotient.mk m).comp b,trivial⟩

def Possible (p : ℕ) (P : ∀ (K : Type) [Field K], (ZMod p →+* K) → Prop) :=
  ∃ (K : Type) (_ : Field K) (f : ZMod p →+* K), P K f

lemma simultaneously (P : ∀ (_i : I) (K : Type) [Field K], (ZMod p →+* K) → Prop)
    (h : ∀ (i : I) (K L : Type) [Field K] [Field L] (f : ZMod p →+* K) (g : K →+* L),
      P i K f → P i L (g.comp f)) (s : Finset I) (hs : ∀ i ∈ s, Possible p (P i)) :
    ∃ (K : Type) (_ : Field K) (f : ZMod p →+* K), ∀ i ∈ s, P i K f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨ZMod p,inferInstance,RingHom.id _,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨K,_,f,hf⟩ := hs a (mem_insert_self _ _)
    obtain ⟨L,_,g,hg⟩ := ih (fun i hi => hs i (mem_insert_of_mem hi))
    obtain ⟨E,_,u,v,_⟩ := common_field f g
    refine ⟨E,inferInstance,u.comp f,fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · exact h i K E f u hf
    rw [show u.comp f = v.comp g from Subsingleton.elim _ _]
    exact h i L E g v (hg i hi)

lemma count_possible (P : ∀ (_i : I) (K : Type) [Field K], (ZMod p →+* K) → Prop)
    (h : ∀ (i : I) (K L : Type) [Field K] [Field L] (f : ZMod p →+* K) (g : K →+* L),
      P i K f → P i L (g.comp f)) (s : Finset I) (hs : ∀ i ∈ s, Possible p (P i))
    {N : ℕ} (hc : ∀ (K : Type) [Field K] [CharP K p] (f : ZMod p →+* K),
      (∀ i : s, P i.val K f) → Fintype.card s ≤ N) : s.card ≤ N := by
  obtain ⟨K,_,f,hf⟩ := simultaneously P h s hs
  have : CharP K p := CharP.of_ringHom_of_ne_zero f p (Fact.out : p.Prime).ne_zero
  exact (Fintype.card_coe s).symm.le.trans (hc K f fun i => hf i.val i.property)
end KmsFkm.Roots

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Roots
variable {p k : ℕ} [Fact p.Prime] {K L : Type} [Field K] [Field L]

def Balanced (k : ℕ) (b : Four → K) (s : K) (x : Four → K) : Prop :=
  (∀ i, x i ^ k = s + b i) ∧ signed x = 0

def Found (k : ℕ) (b : Four → ZMod p) (s : ZMod p) (K : Type) [Field K]
    (f : ZMod p →+* K) : Prop :=
  ∃ x : Four → K, Balanced k (f ∘ b) (f s) x

def Usable (k : ℕ) (b : Four → ZMod p) (s : ZMod p) : Prop :=
  (∀ i, s + b i ≠ 0) ∧ ¬Possible p (Found k b s)

lemma map_signed (g : K →+* L) (x : Four → K) : g (signed x) = signed (g ∘ x) :=
  by simp only [signed,map_sum,map_mul,map_sign,Function.comp_apply]

lemma Balanced.map {b x : Four → K} {s : K} (h : Balanced k b s x) (g : K →+* L) :
    Balanced k (g ∘ b) (g s) (g ∘ x) := by
  constructor
  · intro i; simp only [Function.comp_apply,← map_pow,h.1,map_add]
  · rw [← map_signed,h.2,map_zero]

lemma Balanced.different {b x : Four → K} {s : K} (h : Balanced k b s x)
    (hb : Function.Injective b) : Function.Injective (fun i => x i ^ k) := by
  intro i j he
  simp only [h.1] at he
  exact hb (add_left_cancel he)

lemma Usable.elim {b : Four → ZMod p} {s : ZMod p} (h : Usable k b s)
    (f : ZMod p →+* K) (x : Four → K) (hx : Balanced k (f ∘ b) (f s) x) : False :=
  h.2 ⟨K,inferInstance,f,x,hx⟩

lemma direction_count (hk : 2 ≤ k) (hp : 2*k < p)
    {b : Four → ZMod p} (hb : Function.Injective b) (s : Finset (ZMod p))
    (hs : ∀ t ∈ s, Possible p (Found k b t))
    (hn : ∀ t ∈ s, ∀ i, t+b i ≠ 0) : s.card ≤ countBound k := by
  refine count_possible (Found k b) ?_ s hs ?_
  · intro t K L _ _ f g ht
    obtain ⟨x,hx⟩ := ht
    exact ⟨_,hx.map g⟩
  · intro K _ _ f h
    choose x hx using (show ∀ t : s, ∃ x, Balanced k (f ∘ b) (f t.val) x from h)
    have he (t : s) (i : Four) := (hx t).1 i
    have hi : Function.Injective x := by
      intro t u htu
      have ht := congrArg (fun y : Four → K => y 0 ^ k) htu
      simp only [he] at ht
      exact Subtype.ext (f.injective (add_right_cancel ht))
    refine count_candidates (crit:=false) hk hp x hi (fun t => ?_) (fun t u => ?_)
    · refine ⟨?_,(hx t).different (f.injective.comp hb),(hx t).2,by simp⟩
      intro i hz
      have hy := he t i
      rw [hz,zero_pow (by omega),Function.comp_apply,← map_add] at hy
      exact hn t t.property i (f.injective (hy.symm.trans (map_zero f).symm))
    · have hd (i) : delta k (x t) i = delta k (x u) i := by
        rw [delta,delta,he,he,he,he];ring
      exact ⟨hd 1,hd 2,fun _ => hd 3⟩

def forbidden (k : ℕ) (b : Four → ZMod p) : Finset (ZMod p) := by
  classical
  exact univ.filter (fun s => ¬Usable k b s)

lemma forbidden_card (hk : 2 ≤ k) (hp : 2*k < p)
    {b : Four → ZMod p} (hb : Function.Injective b) :
    (forbidden k b).card ≤ 4 + countBound k := by
  classical
  let H := univ.image (fun i => -b i)
  let T := forbidden k b \ H
  have hh : H.card ≤ 4 := card_image_le.trans_eq (by simp [Four])
  have hn (t) (ht : t ∈ T) (i) : t+b i ≠ 0 := by
    intro h
    exact (mem_sdiff.mp ht).2 (mem_image.mpr ⟨i,mem_univ _,(eq_neg_of_add_eq_zero_left h).symm⟩)
  have ht : T.card ≤ countBound k := by
    refine direction_count hk hp hb T (fun t ht => ?_) hn
    by_contra hx
    exact (mem_filter.mp (mem_sdiff.mp ht).1).2 ⟨hn t ht,hx⟩
  have hsub : forbidden k b ⊆ H ∪ T := fun j hj =>
    mem_union.mpr (or_iff_not_imp_left.mpr fun hn => mem_sdiff.mpr ⟨hj,hn⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hh ht))

lemma two_directions (hk : 2 ≤ k) (hp : 2*k < p) (hq : 5 + countBound k < p)
    {b : Four → ZMod p} (hb : Function.Injective b) :
    ∃ d e, Usable k b d ∧ Usable k b e ∧ d ≠ e := by
  classical
  let S := (univ : Finset (ZMod p)) \ forbidden k b
  have hs : 1 < S.card := by
    rw [show S = _ from rfl,card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
    have := forbidden_card hk hp hb
    omega
  have hu (x) (hx : x ∈ S) : Usable k b x := by
    by_contra hn
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,hn⟩)
  obtain ⟨d,hd⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨e,he,hn⟩ := exists_mem_ne hs d
  exact ⟨e,d,hu _ he,hu _ hd,hn⟩
end KmsFkm.Roots

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Roots
variable {p k : ℕ} [Fact p.Prime] {K Y : Type} [Field K]

def Critical (k : ℕ) (b : Four → ZMod p) (K : Type) [Field K]
    (f : ZMod p →+* K) : Prop :=
  ∃ (s : K) (x : Four → K), Balanced k (f ∘ b) s x ∧
    (∀ i, x i ≠ 0) ∧ moment k 1 x = 0

def Horizon (k : ℕ) (b : Four → ZMod p) (K : Type) [Field K]
    (f : ZMod p →+* K) : Prop :=
  ∃ x : Four → K, (∀ i, x i ^ k = 1) ∧ signed (fun i => f (b i) * x i) = 0

def Outlier (k : ℕ) (b : Four → ZMod p) : Prop :=
  Possible p (Critical k b) ∨ Possible p (Horizon k b)

structure Slice (b : Y → Four → ZMod p) (s : Finset Y) : Prop where
  separate : ∀ y ∈ s, Function.Injective (b y)
  fixed : ∀ y ∈ s, ∀ z ∈ s, ∀ i, i ≠ 3 → b y i = b z i
  last : Set.InjOn (fun y => b y 3) s

omit [Fact p.Prime] in
lemma Slice.subset {s u : Finset Y} {b : Y → Four → ZMod p} (h : Slice b s)
    (hu : u ⊆ s) : Slice b u :=
  ⟨fun y hy => h.separate y (hu hy),
    fun y hy z hz => h.fixed y (hu hy) z (hu hz),h.last.mono hu⟩

lemma critical_count (hk : 2 ≤ k) (hp : 2*k < p)
    (b : Y → Four → ZMod p) (s : Finset Y) (hs : Slice b s)
    (h : ∀ y ∈ s, Possible p (Critical k (b y))) : s.card ≤ countBound k := by
  refine count_possible (fun y => Critical k (b y)) ?_ s h ?_
  · intro i K L _ _ f g he
    obtain ⟨a,x,hx,hn,hm⟩ := he
    exact ⟨g a,g ∘ x,hx.map g,fun i => (map_ne_zero_iff g g.injective).mpr (hn i),by rw [← map_moment,hm,map_zero]⟩
  intro K _ _ f hf
  choose a x hx hn hm using (show ∀ j : s, ∃ a x, Balanced k (f ∘ b j.val) a x ∧
    (∀ i, x i ≠ 0) ∧ moment k 1 x = 0 from hf)
  have he (t : s) (i : Four) : delta k (x t) i = f (b t i) - f (b t 0) := by
    rw [delta,(hx t).1,(hx t).1,Function.comp_apply,Function.comp_apply];ring
  have hb (t u : s) (i : Four) (hi : i ≠ 3) :
      f (b t i) = f (b u i) :=
    congrArg f (hs.fixed _ t.property _ u.property _ hi)
  have hi : Function.Injective x := by
    intro t u htu
    have ht := congrArg (fun z => delta k z 3) htu
    change delta k (x t) 3 = delta k (x u) 3 at ht
    rw [he,he,hb t u 0 (by decide)] at ht
    exact Subtype.ext (hs.last t.property u.property (f.injective (sub_left_inj.mp ht)))
  refine count_candidates (crit:=true) hk hp x hi (fun t => ?_) (fun t u => ?_)
  · exact ⟨hn t,(hx t).different (f.injective.comp (hs.separate _ t.property)),
      (hx t).2,fun _ => hm t⟩
  · have hd (i : Four) (hi : i ≠ 3) : delta k (x t) i = delta k (x u) i := by
      rw [he,he,hb t u i hi,hb t u 0 (by decide)]
    exact ⟨hd 1 (by decide),hd 2 (by decide),by simp⟩

lemma horizon_count (hk : 2 ≤ k)
    (b : Y → Four → ZMod p) (s : Finset Y) (hs : Slice b s)
    (h : ∀ y ∈ s, Possible p (Horizon k (b y))) : s.card ≤ k^4 := by
  classical
  refine count_possible (fun y => Horizon k (b y)) ?_ s h ?_
  · intro i K L _ _ f g he
    obtain ⟨x,hx,hn⟩ := he
    refine ⟨g ∘ x,fun j => by rw [Function.comp_apply,← map_pow,hx,map_one],?_⟩
    have hu := congrArg g hn
    simpa only [map_signed,Function.comp_def,map_mul,map_zero,RingHom.comp_apply] using hu
  intro K _ _ f hf
  choose x hx hn using (show ∀ t : s, ∃ x : Four → K, (∀ i, x i ^ k = 1) ∧
    signed (fun i => f (b t i) * x i) = 0 from hf)
  let S := Polynomial.nthRootsFinset k (1:K)
  have hs' : S.card ≤ k := (Multiset.toFinset_card_le (Polynomial.nthRoots k (1:K))).trans
    (Polynomial.card_roots_X_pow_sub_C (by omega : 0 < k) 1)
  let y : s → Four → S := fun t i =>
    ⟨x t i,(Polynomial.mem_nthRootsFinset (by omega : 0 < k) _).mpr (hx t i)⟩
  have hi : Function.Injective y := by
    intro t u he
    have ht : x t = x u := funext fun i => congrArg Subtype.val (congrFun he i)
    have hv : x u 3 ≠ 0 := by
      intro h0
      have hb := hx u 3
      rw [h0,zero_pow (by omega)] at hb
      exact zero_ne_one hb
    have hc := (hn t).trans (hn u).symm
    rw [ht,signed_eq,signed_eq,hs.fixed _ t.property _ u.property 0 (by decide),
      hs.fixed _ t.property _ u.property 1 (by decide),
      hs.fixed _ t.property _ u.property 2 (by decide)] at hc
    exact Subtype.ext (hs.last t.property u.property (f.injective
      (mul_right_cancel₀ hv (sub_right_inj.mp hc))))
  have hb := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fun,Fintype.card_coe S,show Fintype.card Four = 4 from Fintype.card_fin _] at hb
  exact hb.trans (Nat.pow_le_pow_left hs' _)

lemma outlier_count (hk : 2 ≤ k) (hp : 2*k < p)
    (b : Y → Four → ZMod p) (s : Finset Y) (hs : Slice b s)
    (h : ∀ y ∈ s, Outlier k (b y)) : s.card ≤ countBound k + k^4 := by
  classical
  let T := s.filter (fun y => Possible p (Critical k (b y)))
  have ht : T ⊆ s := filter_subset _ _
  have ha := critical_count hk hp b T (hs.subset ht)
    (fun y hy => (mem_filter.mp hy).2)
  have hb := horizon_count hk b (s \ T) (hs.subset sdiff_subset) (fun y hy =>
    (h y (mem_sdiff.mp hy).1).resolve_left fun hh =>
      (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hh⟩))
  rw [← card_sdiff_add_card_eq_card ht, add_comm]
  exact Nat.add_le_add ha hb
end KmsFkm.Roots

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Roots
variable {K : Type} [Field K] {p k : ℕ} [Fact p.Prime] {b : Four → ZMod p}

lemma signed_div (x : Four → K) (a : K) :
    signed (fun i => x i / a) = signed x / a := by
  rw [signed,signed,sum_div]
  exact sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm

lemma rev_div (k : ℕ) (a b : K) : rev k (a/b) = rev k a / rev k b := by
  rw [rev,rev,rev,inv_div,div_pow,inv_pow,inv_pow]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

lemma balanced_scale [IsAlgClosed K] (hk : 1 ≤ k) (x : Four → K) (b : Four → K)
    (X S : K) (hs : S ≠ 0) (he : ∀ i, x i ^ k = X + b i * S) (hb : signed x = 0) :
    ∃ t : K, t ≠ 0 ∧ Balanced k b (X/S) (fun i => x i/t) := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq S (by omega : 0 < k)
  have hn : t ≠ 0 := fun h => hs (ht.symm.trans (by rw [h,zero_pow (by omega)]))
  refine ⟨t,hn,fun i => ?_,?_⟩
  · rw [div_pow,he,ht,add_div,mul_div_cancel_right₀ _ hs]
  rw [signed_div,hb,zero_div]

lemma outlier_of_critical [IsAlgClosed K] (hk : 1 ≤ k) (f : ZMod p →+* K)
    (x : Four → K) (X S : K) (he : ∀ i, x i ^ k = X + f (b i) * S)
    (hx : ∀ i, x i ≠ 0) (hb : signed x = 0) (h1 : moment k 1 x = 0)
    (h2 : signed (fun i => f (b i) * rev k (x i)) = 0) : Outlier k b := by
  by_cases hs : S = 0
  · have hp (i : Four) : x i ^ k = X := by rw [he,hs,mul_zero,add_zero]
    have hz : X ≠ 0 := (hp 0) ▸ pow_ne_zero k (hx 0)
    refine Or.inr ⟨K,inferInstance,f,fun i => x i / x 0,fun i => ?_,?_⟩
    · rw [div_pow,hp,hp,div_self hz]
    have hu (i : Four) : f (b i) * rev k (x i) = f (b i) * x i / X := by
      rw [rev,inv_pow,hp,div_eq_mul_inv,mul_assoc]
    simp_rw [hu] at h2
    rw [signed_div, div_eq_zero_iff] at h2
    simp only [← mul_div_assoc]
    rw [signed_div,h2.resolve_right hz,zero_div]
  obtain ⟨t,ht,h⟩ := balanced_scale hk x (f ∘ b) X S hs he hb
  refine Or.inl ⟨K,inferInstance,f,X/S,_,h,fun i => div_ne_zero (hx i) ht,?_⟩
  rw [moment_one] at h1 ⊢
  simp_rw [rev_div]
  rw [signed_div,h1,zero_div]

lemma usable_contradiction [IsAlgClosed K] (hk : 1 ≤ k) {d : ZMod p} (hd : Usable k b d)
    (f : ZMod p →+* K) (x : Four → K) (t : K) (ht : t ≠ 0)
    (he : ∀ i, x i ^ k = (f d + f (b i)) * t) (hb : signed x = 0) : False := by
  obtain ⟨u,_,hu⟩ := balanced_scale hk x (f ∘ b) (f d * t) t ht
    (fun i => (he i).trans (add_mul _ _ _)) hb
  rw [mul_div_cancel_right₀ _ ht] at hu
  exact hd.elim f _ hu
end KmsFkm.Roots

end
end
