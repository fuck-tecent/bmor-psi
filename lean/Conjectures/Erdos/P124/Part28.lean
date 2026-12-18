import Conjectures.Erdos.P124.Part27
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

lemma evFixed_mono (he : evFixed B s) (hδ : 0 < δ) (hδ' : δ ≤ s) :
    evFixed B δ := by
  obtain ⟨A,hA,h⟩ := he
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with W hw
  intro h S hp hd
  exact (Finset.sum_le_sum (fun a _ => pow_le_pow_left₀ hδ.le hδ'
    (evG B W a h))).trans (hw h S hp hd)

lemma evSchedule_weights (hr : evRoutine B U ρ L) (he : evWide B C)
    (hs : 0 < s) (hs' : s*ρ < 1) :
    ∃ r : ℝ, s < r ∧ r < 1 ∧ evFixed B r ∧ evVary B r ∧ evRemote B s r := by
  have hp : 0 < ρ := by linarith only [hr.pos]
  obtain ⟨r,h₁,h₂⟩ := exists_between ((lt_div_iff₀ hp).mpr hs')
  have hr' := (lt_div_iff₀ hp).mp h₂
  have hr₀ := hs.trans h₁
  have hr₁ : r < 1 := by nlinarith only [hr₀,hr',hr.pos]
  obtain ⟨δ,hδ,hδ',hδ''⟩ := evChoose_left (f:=fun d => r*d^2*d) (by fun_prop)
    (by norm_num : (0:ℝ) < 1) (by simpa using h₁ : s < r*1^2*1)
  obtain ⟨A,ha,hA⟩ := evBranch_of hr hr₀ hr'
  have hf := evFixed_of he hr₀ hr₁.le hδ hδ' ha hA
  have h₃ : r*δ^2*δ ≤ r*δ^2 := mul_le_of_le_one_right (by positivity) hδ'.le
  have h₄ : r*δ^2 < 1 :=
    (mul_le_of_le_one_right hr₀.le (pow_le_one₀ hδ.le hδ'.le)).trans_lt hr₁
  exact ⟨r*δ^2*δ,hδ'',h₃.trans_lt h₄,evFixed_mono hf (by positivity) h₃,
    evVary_of he hf (by positivity) h₄.le hδ hδ',evRemote_of hr hs hs' hδ''.le⟩

lemma evSchedule_rate (hC : (C:ℝ)+4 ≤ A) (hj : j ≤ evCost C n*(u+1)) :
    (j:ℝ) ≤ A*((u:ℝ)+1)*(Nat.log 2 (n+2)+1) := by
  have hh : (j:ℝ) ≤ ((C:ℝ)+4)*(Nat.log 2 (n+2)+1)*(u+1) := by
    unfold evCost at hj
    exact_mod_cast hj
  rw [mul_right_comm A]
  exact hh.trans (by gcongr)

theorem evSchedules (hr : evRoutine B U ρ L) (he : evWide B C)
    (h3 : B.card = 3) (hb : ∀ b ∈ B, 2 ≤ b) (hs : 0 < s) (hs' : s*ρ < 1) :
    epvSchedules B s := by
  obtain ⟨r,hr₀,hr₁,⟨A,hA,hf⟩,⟨M,hM,hv⟩,⟨θ,D,hθ,hθ',hD,hd⟩⟩ :=
    evSchedule_weights hr he hs hs'
  obtain ⟨W₀,hw₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop 1).and (hf.and (hv.and hd)))
  have hw (W) (hW : W₀ ≤ W) : 1 ≤ 8*W := by
    have := (hw₀ W hW).1
    omega
  let Z := A + M + D + (C:ℝ) + 4
  have ha : A ≤ Z := by unfold Z; linarith
  have hm : M ≤ Z := by unfold Z; linarith
  have hd' : D ≤ Z := by unfold Z; linarith
  have hc : (C:ℝ)+4 ≤ Z := by unfold Z; linarith
  have hr' := hs.trans hr₀
  refine ⟨r,θ,Z,W₀,evAllowance B (evStrength B),evG B,
    hs,hr₀,hr₁,⟨hθ,hθ'⟩,hA.trans ha,(hw₀ W₀ le_rfl).1,
    evG_mono B,fun _ _ _ hh => evRank_start _ hh,?_,?_,?_,?_,?_,?_⟩
  · intro W a h _ hh
    exact evG_chain h3 hb he hh a
  · intro W h hW S hp hu
    exact ((hw₀ W hW).2.1 h S hp hu).trans ha
  · intro W h x hW S hp hu
    exact ((hw₀ W hW).2.2.1 h x S hp hu).trans (mul_le_mul_of_nonneg_right hm (by positivity))
  · intro W a N j hW hw ha
    apply ((hw₀ W hW).2.2.2 a N j hw ha).trans
    gcongr
  · intro W a b n j hW hl hu
    have hu' : b-a ≤ 8*W*2^n :=
      hu.trans (by simpa using Nat.mul_le_mul_right (2^n) (hw W hW))
    have hh := evG_pair he le_rfl (hw W hW) hl hu'
    have h₀ := evSchedule_rate hc (hh.trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _)) 1)))
    simpa only [Nat.cast_add] using h₀
  intro W a n j hW ha hu
  exact evSchedule_rate hc (evG_absolute he le_rfl (hw W hW) ha hu)

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r : Fin 3 → ℕ} {c : Fin 3 → ℤ}

def emTrip (d : ℕ) := d = 6 ∨ d = 7

def emRad (d : ℕ) : Fin 3 → ℕ := ![81,4,d]

def emQ (d l : ℕ) (i : Fin 3) : ℕ := epfQ (emRad d i) l

def emB (d : ℕ) : Finset ℕ := {81,4,d}

lemma emRad_mem (d : ℕ) (i : Fin 3) : emRad d i ∈ emB d := by
  fin_cases i <;> simp [emB,emRad]

lemma emTrip.base (hd : emTrip d) (hb : b ∈ emB d) : 2 ≤ b ∧ b ≤ 81 := by
  simp only [emB,mem_insert,mem_singleton] at hb
  unfold emTrip at hd
  omega

lemma emTrip.radix (hd : emTrip d) (i : Fin 3) : 2 ≤ emRad d i ∧ emRad d i ≤ 81 :=
  hd.base (emRad_mem d i)

lemma emQ_size (hd : emTrip d) (l : ℕ) (i : Fin 3) : 2^l ≤ emQ d l i ∧ emQ d l i ≤ 81*2^l :=
  ⟨epfQ_ge (hd.radix i).1 _,(epfQ_lt (hd.radix i).1 _).le.trans
    (Nat.mul_le_mul_right _ (hd.radix i).2)⟩

lemma emQ_pos (hd : emTrip d) (l : ℕ) (i : Fin 3) : 0 < emQ d l i :=
  (Nat.two_pow_pos _).trans_le (emQ_size hd l i).1

structure emWitness (Q r : Fin 3 → ℕ) (w k : ℕ) (x : ℝ) : Prop where
  pos : ∀ i, 0 < r i
  bound : ∀ i, r i ≤ 2^w
  near : ∀ i, (2:ℝ)^k * |(Q i:ℝ)*x-r i| ≤ 1

lemma emWitness_entry {z : ℤ} (h : 2*p*|x| ≤ (2:ℝ)^w)
    (hu : (4:ℝ) ≤ D*p*|x|) (hd : 8 ≤ D)
    (he : (D:ℝ)*2^k*|p*x-z| ≤ 1) :
    0 < z.natAbs ∧ z.natAbs ≤ 2^w ∧
      (2:ℝ)^k * |p*|x| - (z.natAbs:ℝ)| ≤ 1 := by
  have hd' : (8:ℝ) ≤ D := by exact_mod_cast hd
  have h₀ : (D:ℝ)*|p*x-z| ≤ 1 := by
    apply le_trans _ he
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num))) (abs_nonneg _)
  have h₁ : 0 < z.natAbs := by
    apply Int.natAbs_pos.mpr
    intro hz
    rw [hz,Int.cast_zero,sub_zero,abs_mul,Nat.abs_cast] at h₀
    linarith only [hu,h₀]
  have h₂ : (2:ℝ)^k * |p*|x| - (z.natAbs:ℝ)| ≤ 1 := by
    apply le_trans _ he
    apply mul_le_mul (le_mul_of_one_le_left (by positivity) (by linarith))
      _ (abs_nonneg _) (by positivity)
    simpa only [abs_mul,Nat.abs_cast,Nat.cast_natAbs,Int.cast_abs] using
      abs_abs_sub_abs_le_abs_sub (p*x) (z:ℝ)
  have h₃ : (z.natAbs:ℝ) ≤ 2^w := by
    have hh := (mul_le_mul_of_nonneg_right hd' (abs_nonneg ((p:ℝ)*x-z))).trans h₀
    have hy := abs_sub_le (z:ℝ) ((p:ℝ)*x) 0
    rw [sub_zero,sub_zero,abs_sub_comm,abs_mul,Nat.abs_cast] at hy
    rw [Nat.cast_natAbs,Int.cast_abs]
    linarith only [hy,h,hh,one_le_pow₀ (n:=w) (by norm_num : (1:ℝ) ≤ 2)]
  exact ⟨h₁,by exact_mod_cast h₃,h₂⟩

lemma emWitness_of (hd : emTrip d) (he : ¬evAt (emB d) a w (w+k)) :
    ∃ (r : Fin 3 → ℕ) (x : ℝ), emWitness (emQ d (a+w)) r w k x := by
  have hh : evBlocked (emB d) (evStrength (emB d)) a (a+w) (a+w+k) :=
    by rw [add_assoc]; exact not_not.mp he
  obtain ⟨x,r,hr,hx⟩ := hh
  have hl := evBlocked_lower (l:=a+w) (u:=a+w+k) (x:=x) (fun _ hb => (hd.base hb).1)
    hr (fun i => (hx i).2)
  let f (i : Fin 3) : emB d := ⟨emRad d i,emRad_mem d i⟩
  have h (i : Fin 3) : 0 < (r (f i)).natAbs ∧ (r (f i)).natAbs ≤ 2^w ∧
      (2:ℝ)^k * |emQ d (a+w) i*|x| - ((r (f i)).natAbs:ℝ)| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := hx (f i)
    rw [Nat.add_sub_cancel_left] at h₁ h₂
    push_cast at h₁ h₂
    exact emWitness_entry h₁ (hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (epfQ_ge_real (hd.radix i).1 _) (by positivity))
      (abs_nonneg x))) (evStrength_ge _) h₂
  exact ⟨fun i => (r (f i)).natAbs,|x|,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2⟩

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r : Fin 3 → ℕ} {c : Fin 3 → ℤ}

def emP : Finset ℕ := {2,3,7}

lemma emP_prime : ∀ p ∈ emP, Nat.Prime p := by
  intro p hp
  simp only [emP,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> decide

noncomputable def emPlace := esQPlace emP emP_prime

lemma emPlaces : esPlaces emPlace := esQPlaces emP emP_prime

lemma emBill (hd : emTrip d) (i : Fin 3) : egBill emPlace (emRad d i) = 1 := by
  apply egBill_prime emP_prime (by have := (hd.radix i).1; omega)
  have h₂ : (2:ℕ).Prime := by decide
  have h₃ : (3:ℕ).Prime := by decide
  have h₇ : (7:ℕ).Prime := by decide
  have h₄ : (4:ℕ).primeFactors = {2} :=
    (Nat.primeFactors_pow 2 (k:=2) (by decide)).trans h₂.primeFactors
  have h₆ : (6:ℕ).primeFactors = ({2} ∪ {3} : Finset ℕ) :=
    (Nat.primeFactors_mul (a:=2) (b:=3) (by decide) (by decide)).trans
      (by rw [h₂.primeFactors,h₃.primeFactors])
  have h₈₁ : (81:ℕ).primeFactors = {3} :=
    (Nat.primeFactors_pow 3 (k:=4) (by decide)).trans h₃.primeFactors
  rcases hd with rfl|rfl <;> fin_cases i <;>
    simp [emRad,h₄,h₆,h₇.primeFactors,h₈₁,emP]

lemma emBill_Q (hd : emTrip d) (l : ℕ) (i : Fin 3) : egBill emPlace (emQ d l i) = 1 :=
  egBill_power (emBill hd i) _

variable {σ : Type} [Fintype σ]

noncomputable def emMap (A : Matrix σ σ ℤ) : Option emP → Matrix σ σ ℤ
  | none => A
  | some _ => 1

lemma emMap_det {A : Matrix σ σ ℤ} (ha : A.det ≠ 0) : ∀ v, (emMap A v).det ≠ 0 := by
  rintro (_|v)
  · exact ha
  simp [emMap]

lemma emMap_bill {r z : ℤ} {s : ℝ} (hz : egBill emPlace z = 1) (hr : z ∣ r)
    (hs : 0 ≤ s) :
    (esArch z * s) * (∏ v : emP, emPlace (some v) r) ≤ s := by
  obtain ⟨y,rfl⟩ := hr
  simp only [AbsoluteValue.map_mul,prod_mul_distrib]
  rw [egBill,Fintype.prod_option,emPlaces.arch] at hz
  have hh : (∏ v : emP, emPlace (some v) y) ≤ 1 := by
    simpa using Finset.prod_le_prod₀ (s:=univ) (fun v _ => (emPlace (some v)).nonneg y)
      (fun v _ => emPlaces.finite v y)
  calc _
    _ = (esArch z * (∏ v : emP, emPlace (some v) z)) *
          (s * (∏ v : emP, emPlace (some v) y)) := by ring
    _ ≤ s := by rw [hz,one_mul]; exact mul_le_of_le_one_right hs hh

lemma emMap_upper (A : Matrix σ σ ℤ) {r z : σ → ℤ} {s : σ → ℝ}
    (hz : ∀ i, egBill emPlace (z i) = 1) (hr : ∀ i, z i ∣ r i)
    (hs : ∀ i, 0 ≤ s i)
    (he : ∀ i, esArch ((A *ᵥ r) i) ≤ esArch (z i) * s i) :
    esProd emPlace (emMap A) r ≤ ∏ i,s i := by
  rw [esProd,Fintype.prod_option,emPlaces.arch]
  simp only [emMap,Matrix.one_mulVec]
  rw [prod_comm (f:=fun v i => emPlace (some v) (r i)),←prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i _
    exact mul_nonneg (esArch.nonneg _) (prod_nonneg fun _ _ => (emPlace _).nonneg _)
  intro i _
  exact (mul_le_mul_of_nonneg_right (he i) (prod_nonneg fun _ _ => (emPlace _).nonneg _)).trans
    (emMap_bill (hz i) (hr i) (hs i))

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r : Fin 3 → ℕ} {c : Fin 3 → ℤ}

def emScale (Q : Fin 3 → ℕ) : Fin 3 → ℕ := ![Q 1*Q 2,Q 0*Q 2,Q 0*Q 1]

lemma emScale_eq (Q : Fin 3 → ℕ) (i : Fin 3) :
    emScale Q i * Q i = Q 0*Q 1*Q 2 := by
  fin_cases i <;> simp [emScale] <;> ring

lemma emScale_pos (h : ∀ i, 0 < Q i) (i : Fin 3) : 0 < emScale Q i := by
  fin_cases i <;> exact Nat.mul_pos (h _) (h _)

lemma emScale_upper (h : ∀ i, Q i ≤ H) (i : Fin 3) : emScale Q i ≤ H*H := by
  fin_cases i <;> exact Nat.mul_le_mul (h _) (h _)

lemma emScale_lower (h : ∀ i, H ≤ Q i) (i : Fin 3) : H*H ≤ emScale Q i := by
  fin_cases i <;> exact Nat.mul_le_mul (h _) (h _)

lemma emScale_bill (h : ∀ i, egBill emPlace (Q i) = 1) (i : Fin 3) :
    egBill emPlace (emScale Q i) = 1 := by
  fin_cases i <;> simp [emScale,Nat.cast_mul,egBill_mul,h]

def emPoint (Q r : Fin 3 → ℕ) (i : Fin 3) : ℤ := emScale Q i * (r i:ℤ)

lemma emPoint_arch (Q r : Fin 3 → ℕ) (i : Fin 3) :
    esArch (emPoint Q r i) = (emScale Q i:ℝ) * r i := by
  rw [emPoint,AbsoluteValue.map_mul,esArch_natAbs,esArch_natAbs,
    Int.natAbs_natCast,Int.natAbs_natCast]

lemma emPoint_bound (hd : emTrip d) (hw : emWitness (emQ d l) r w k x) (hl : l ≤ 2*w)
    (hw' : 1 ≤ w) (i : Fin 3) :
    esArch (emPoint (emQ d l) r i) ≤ (2:ℝ)^(19*w) := by
  have hh (j) : emQ d l j ≤ 2^(9*w) := by
    apply (emQ_size hd l j).2.trans
    have hu := Nat.mul_le_mul_right (2^l) (show 81 ≤ 2^7 by decide)
    rw [←pow_add] at hu
    exact hu.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hu := Nat.mul_le_mul (emScale_upper hh i) (hw.bound i)
  rw [←pow_add,←pow_add,show 9*w+9*w+w=19*w by omega] at hu
  rw [emPoint_arch]
  exact_mod_cast hu

def emBasis : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1,0,0;-1,1,0;-1,0,1]

lemma emBasis_det : emBasis.det ≠ 0 := by
  norm_num [emBasis,Matrix.det_fin_three]

lemma emBasis_eval (z : Fin 3 → ℤ) :
    (emBasis *ᵥ z) = ![z 0,z 1-z 0,z 2-z 0] := by
  ext i
  fin_cases i <;> simp [emBasis,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r : Fin 3 → ℕ} {c : Fin 3 → ℤ}

lemma emScale_ratio (hd : emTrip d) (l : ℕ) (i j : Fin 3) :
    emScale (emQ d l) j ≤ 81*81*emScale (emQ d l) i := by
  apply (emScale_upper (fun b => (emQ_size hd l b).2) j).trans
  rw [show 81*2^l*(81*2^l) = 81*81*(2^l*2^l) by ring]
  exact Nat.mul_le_mul_left _ (emScale_lower (fun b => (emQ_size hd l b).1) i)

lemma emPoint_distance (hw : emWitness Q r w k x) (i : Fin 3) :
    (2:ℝ)^k * |(emPoint Q r i:ℝ) - ((Q 0*Q 1*Q 2:ℕ):ℝ)*x| ≤ emScale Q i := by
  rw [←emScale_eq Q i,emPoint]
  push_cast
  rw [mul_assoc,←mul_sub,abs_mul,Nat.abs_cast,mul_left_comm,abs_sub_comm]
  exact mul_le_of_le_one_right (by positivity) (hw.near i)

lemma emPoint_diff (hd : emTrip d) (hw : emWitness (emQ d l) r w k x) (i j : Fin 3) :
    esArch (emPoint (emQ d l) r i - emPoint (emQ d l) r j) ≤
      esArch (emScale (emQ d l) i) * ((2:ℝ)^13/2^k) := by
  rw [esArch_val,Int.cast_sub,esArch_natAbs,Int.natAbs_natCast,←mul_div_assoc,
    le_div_iff₀ (by positivity),mul_comm _ ((2:ℝ)^k)]
  let Q := emQ d l
  let y := ((Q 0*Q 1*Q 2:ℕ):ℝ)*x
  have hh : |(emPoint Q r i:ℝ)-emPoint Q r j| ≤
      |(emPoint Q r i:ℝ)-y| + |(emPoint Q r j:ℝ)-y| := by
    rw [abs_sub_comm _ y]
    linarith only [abs_sub_le (emPoint Q r i:ℝ) y (emPoint Q r j:ℝ),
      abs_sub_comm (emPoint Q r i:ℝ) y,abs_sub_comm (emPoint Q r j:ℝ) y]
  apply (mul_le_mul_of_nonneg_left hh (show 0 ≤ (2:ℝ)^k by positivity)).trans
  rw [mul_add]
  apply (add_le_add (emPoint_distance hw i) (emPoint_distance hw j)).trans
  have h₀ : (emScale Q j:ℝ) ≤ 81*81*emScale Q i := by exact_mod_cast emScale_ratio hd l i j
  change (emScale Q i:ℝ) + emScale Q j ≤ emScale Q i*(2:ℝ)^13
  linarith only [h₀,Nat.cast_nonneg (α:=ℝ) (emScale Q i)]

lemma emPoint_product (hd : emTrip d) (hw : emWitness (emQ d l) r w k x)
    (hh : h+w+26 ≤ 2*k) :
    (2:ℝ)^h * esProd emPlace (emMap emBasis) (emPoint (emQ d l) r) ≤ 1 := by
  let Q := emQ d l
  let z (i : Fin 3) := (emScale Q i:ℤ)
  let s : Fin 3 → ℝ := ![(2:ℝ)^w,(2:ℝ)^13/2^k,(2:ℝ)^13/2^k]
  have hs (i : Fin 3) : 0 ≤ s i := by fin_cases i <;> simp [s] <;> positivity
  have he (i : Fin 3) :
      esArch ((emBasis *ᵥ emPoint Q r) i) ≤ esArch (z i)*s i := by
    rw [emBasis_eval]
    fin_cases i
    · change esArch (emPoint Q r 0) ≤ esArch (emScale Q 0)*(2:ℝ)^w
      rw [emPoint_arch,esArch_natAbs,Int.natAbs_natCast]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hw.bound 0) (by positivity)
    · exact emPoint_diff hd hw 1 0
    exact emPoint_diff hd hw 2 0
  have hp := emMap_upper emBasis (z:=z) (emScale_bill (emBill_Q hd l))
    (fun _ => dvd_mul_right _ _) hs he
  apply (mul_le_mul_of_nonneg_left hp (show 0 ≤ (2:ℝ)^h by positivity)).trans
  simp only [s,Fin.prod_univ_succ,Finset.prod_empty,Fintype.prod_empty,
    Fin.cons_zero,Fin.cons_succ,mul_one]
  change (2:ℝ)^h*(2^w*(2^13/2^k*(2^13/2^k))) ≤ 1
  rw [div_mul_div_comm,←mul_div_assoc,←mul_div_assoc,div_le_one (by positivity),
    ←pow_add,←pow_add,←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r : Fin 3 → ℕ} {c : Fin 3 → ℤ}

lemma emSmall_pair (hp : 0 < p) (hq : q ≤ 81*p) (hh : 0 < h) (hh' : 82*h < 2^k)
    (hu : (2:ℝ)^k * |p*x-u| ≤ 1) (hv : (2:ℝ)^k * |q*x-v| ≤ 1)
    (hd : p ∣ h*u) : u*q = v*p := by
  obtain ⟨z,hz⟩ := hd
  have he : (h:ℝ)*u = p*z := by exact_mod_cast hz
  have hu' : (2:ℝ)^k * |p*(h*x-z)| ≤ h := by
    rw [show (p:ℝ)*(h*x-z) = h*(p*x-u) by linarith only [he],abs_mul,Nat.abs_cast,mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) hu
  have hq' : (q:ℝ) ≤ 81*p := by exact_mod_cast hq
  have hh₁ : (2:ℝ)^k * |q*(h*x-z)| ≤ 81*h := by
    rw [abs_mul,Nat.abs_cast] at hu' ⊢
    linarith only [hu',mul_le_mul_of_nonneg_right hq' (show 0 ≤ (2:ℝ)^k*|h*x-z| by positivity)]
  have hh₂ : (2:ℝ)^k * |(h:ℝ)*v-q*z| ≤ 82*h := by
    have hu₂ := abs_sub (q*(h*x-z)) (h*(q*x-v))
    rw [show q*(h*x-z)-h*(q*x-v) = h*v-(q:ℝ)*z by ring,abs_mul (h:ℝ),Nat.abs_cast] at hu₂
    linarith only [hh₁,mul_le_mul_of_nonneg_left hu₂ (show 0 ≤ (2:ℝ)^k by positivity),
      mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) h)]
  have hh₃ : (2:ℝ)^k * Nat.dist (h*v) (q*z) ≤ 82*h := by
    rw [epfNat_dist_real]
    push_cast
    exact hh₂
  have hh₄ : h*v = q*z := by
    have hl : 2^k * Nat.dist (h*v) (q*z) ≤ 82*h := by exact_mod_cast hh₃
    by_contra hn
    have hpos : 0 < Nat.dist (h*v) (q*z) := by unfold Nat.dist; omega
    exact hh'.not_ge ((by simpa using Nat.mul_le_mul_left (2^k) hpos :
      2^k ≤ 2^k*Nat.dist (h*v) (q*z)).trans hl)
  apply Nat.eq_of_mul_eq_mul_left hh
  rw [←mul_assoc,hz,←mul_assoc h v,hh₄]
  ring

lemma emSmall_point {i j : Fin 3} (hd : emTrip d) (hw : emWitness (emQ d l) r w k x)
    (hh : 0 < h) (hh' : 82*h < 2^k) (he : emQ d l i ∣ h*r i) :
    r i*emQ d l j = r j*emQ d l i :=
  emSmall_pair (emQ_pos hd _ _)
    ((emQ_size hd l j).2.trans (Nat.mul_le_mul_left _ (emQ_size hd l i).1))
    hh hh' (hw.near i) (hw.near j) he

lemma emPoint_distinct (hd : emTrip d) (hw : emWitness (emQ d l) r w k x)
    (hl : 1 ≤ l) (hw' : w ≤ l) :
    r 1*emQ d l 0 ≠ r 0*emQ d l 1 :=
  evWitness_nontrivial (a:=81) (b:=4) (by decide) (by decide) (by decide)
    hl hw' (hw.pos 0) (hw.bound 0) (hw.pos 1) (hw.bound 1)

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r : Fin 3 → ℕ} {c : Fin 3 → ℤ}

lemma emFactor_size (hw : 48*(8*n+16) ≤ w) (hl : 16*l ≤ 17*w) (hk : 2*w ≤ 3*k)
    (hu : 82*u ≤ 2^n) (hg : b ≤ 3^epfQIdx 6 l) :
    82*(u*b) < 2^k := by
  have hh : b^8 ≤ 2^(5*l+15) := by
    apply (Nat.pow_le_pow_left hg 8).trans
    rw [←pow_mul,mul_comm,pow_mul]
    apply (Nat.pow_le_pow_left (show 3^8 ≤ 6^5 by decide) (epfQIdx 6 l)).trans
    rw [←pow_mul,mul_comm,pow_mul]
    have h₀ : 6^epfQIdx 6 l ≤ 2^(l+3) := by
      rw [pow_add,mul_comm]
      exact (epfQ_lt (by decide : 2 ≤ 6) _).le.trans
        (Nat.mul_le_mul_right _ (by decide))
    apply (Nat.pow_le_pow_left h₀ 5).trans
    rw [←pow_mul]
    exact le_of_eq (congrArg (fun x => 2^x) (by omega))
  apply (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 8 ≠ 0)).mp
  rw [←mul_assoc,mul_pow,←pow_mul]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left hu 8) hh).trans_lt
  rw [←pow_mul,←pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

lemma emFactor_left (hd : emTrip d) (hw : 48*(8*n+16) ≤ w) (hl : 16*l ≤ 17*w)
    (hk : w ≤ 2*k) (hk' : d = 6 → 2*w ≤ 3*k) (hu : 82*u ≤ 2^n) :
    ∃ b v : ℕ, emQ d l 2 = b*v ∧ Nat.Coprime (emQ d l 0) v ∧
      0 < b ∧ 82*(u*b) < 2^k := by
  rcases hd with rfl|rfl
  · let e := epfQIdx 6 l
    exact ⟨3^e,2^e,(show 6^e=3^e*2^e from mul_pow 3 2 e),
      (show Nat.Coprime 81 2 by decide).pow _ _,by positivity,
      emFactor_size hw hl (hk' rfl) hu le_rfl⟩
  exact ⟨1,emQ 7 l 2,(one_mul _).symm,(show Nat.Coprime 81 7 by decide).pow _ _,by decide,
    by rw [mul_one]; exact hu.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

lemma emFactor_right (hd : emTrip d) (hw : 48*(8*n+16) ≤ w) (hl : 16*l ≤ 17*w)
    (hk : w ≤ 2*k) (hk' : d = 6 → 2*w ≤ 3*k) (hu : 82*u ≤ 2^n) :
    ∃ b v : ℕ, emQ d l 2 = b*v ∧ Nat.Coprime (emQ d l 1) v ∧
      0 < b ∧ 82*(u*b) < 2^k := by
  rcases hd with rfl|rfl
  · let e := epfQIdx 6 l
    exact ⟨2^e,3^e,(show 6^e=2^e*3^e from mul_pow 2 3 e),
      (show Nat.Coprime 4 3 by decide).pow _ _,by positivity,
      emFactor_size hw hl (hk' rfl) hu (Nat.pow_le_pow_left (by decide) _)⟩
  exact ⟨1,emQ 7 l 2,(one_mul _).symm,(show Nat.Coprime 4 7 by decide).pow _ _,by decide,
    by rw [mul_one]; exact hu.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r : Fin 3 → ℕ} {c : Fin 3 → ℤ}

lemma emDivisor (h : c ⬝ᵥ emPoint Q r = 0) :
    Q 0 ∣ (c 0).natAbs * (Q 1*Q 2*r 0) ∧ Q 1 ∣ (c 1).natAbs * (Q 0*Q 2*r 1) := by
  simp [dotProduct,Fin.sum_univ_succ,emPoint,emScale] at h
  have h₀ : (Q 0:ℤ) ∣ c 0 * (Q 1*Q 2*(r 0:ℤ)) := by
    refine ⟨-(c 1 * Q 2 * r 1 + c 2 * Q 1 * r 2),?_⟩
    linarith only [h]
  have h₁ : (Q 1:ℤ) ∣ c 1 * (Q 0*Q 2*(r 1:ℤ)) := by
    refine ⟨-(c 0 * Q 2 * r 0 + c 2 * Q 0 * r 2),?_⟩
    linarith only [h]
  rw [Int.natCast_dvd] at h₀ h₁
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using And.intro h₀ h₁

lemma emDivisor_small (h : p ∣ k*(q*n*m)) (hpq : Nat.Coprime p q)
    (hn : n = b*v) (hpv : Nat.Coprime p v) : p ∣ k*b*m := by
  apply (hpq.mul_right hpv).dvd_of_dvd_mul_right
  rwa [show k*b*m*(q*v) = k*(q*n*m) by rw [hn]; ring]

lemma emNoRel (hd : emTrip d) (hw : 48*(8*n+16) ≤ w) (hl : 16*l ≤ 17*w)
    (hl' : w ≤ l) (hk : w ≤ 2*k) (hk' : d = 6 → 2*w ≤ 3*k)
    (he : emWitness (emQ d l) r w k x)
    (hc : c ≠ 0) (hn : ∀ i, 82*(c i).natAbs ≤ 2^n) :
    c ⬝ᵥ emPoint (emQ d l) r ≠ 0 := by
  intro h
  have hcop : Nat.Coprime (emQ d l 0) (emQ d l 1) := (show Nat.Coprime 81 4 by decide).pow _ _
  have h₀ := emPoint_distinct hd he (by omega) hl'
  obtain ⟨h₁,h₂⟩ := emDivisor h
  by_cases hc₀ : c 0 = 0
  · by_cases hc₁ : c 1 = 0
    · have hp : emPoint (emQ d l) r 2 ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (emScale_pos (emQ_pos hd l) 2).ne')
          (by exact_mod_cast (he.pos 2).ne')
      rw [dotProduct,Fin.sum_univ_three,hc₀,hc₁,zero_mul,zero_mul,zero_add,zero_add] at h
      have hc₂ := (mul_eq_zero.mp h).resolve_right hp
      exact hc (funext fun i => by fin_cases i <;> assumption)
    obtain ⟨b,v,hv,hv',hb,hb'⟩ := emFactor_right hd hw hl hk hk' (hn 1)
    have h₃ := emDivisor_small h₂ hcop.symm hv hv'
    exact h₀ (emSmall_point hd he (Nat.mul_pos (Int.natAbs_pos.mpr hc₁) hb) hb' h₃)
  obtain ⟨b,v,hv,hv',hb,hb'⟩ := emFactor_left hd hw hl hk hk' (hn 0)
  have h₃ := emDivisor_small h₁ hcop hv hv'
  exact h₀ (emSmall_point hd he (Nat.mul_pos (Int.natAbs_pos.mpr hc₀) hb) hb' h₃).symm

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r : Fin 3 → ℕ} {c : Fin 3 → ℤ}

lemma emLarge_scale (hD : 1 ≤ D) (hw : (n+26)*(2*D) ≤ w)
    (hk : (D+1)*w ≤ D*(2*k)) :
    ∃ h : ℕ, n ≤ h ∧ 19*w ≤ 76*D*h ∧ h+w+26 ≤ 2*k := by
  let h := w/(2*D)
  have hD' : 0 < 2*D := by omega
  have hh : n+26 ≤ h := (Nat.le_div_iff_mul_le hD').mpr hw
  have h₀ : h*(2*D) ≤ w := Nat.div_mul_le_self _ _
  have h₁ : w < (h+1)*(2*D) := (Nat.div_lt_iff_lt_mul hD').mp (Nat.lt_succ_self h)
  refine ⟨h,by omega,?_,?_⟩
  · have hh' : 1 ≤ h := by omega
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < D from hD)
  nlinarith

lemma emStandard {σ : Type} [Fintype σ] (K : ℕ) {A : Matrix σ σ ℤ} (ha : A.det ≠ 0) :
    ∃ F : Finset (σ → ℤ), ∀ᶠ h : ℕ in atTop, ∀ z : σ → ℤ,
      (∀ i, esArch (z i) ≤ (2:ℝ)^(K*h)) →
      (2:ℝ)^h * esProd emPlace (emMap A) z ≤ 1 → ∃ y ∈ F, y ≠ 0 ∧ y ⬝ᵥ z = 0 :=
  egStandard K emPlaces _ (emMap_det ha)

lemma emLarge (hd : emTrip d) (hD : 1 ≤ D) :
    ∀ᶠ w : ℕ in atTop, ∀ k l : ℕ, (D+1)*w ≤ D*(2*k) → (d = 6 → 2*w ≤ 3*k) →
      w ≤ l → 16*l ≤ 17*w → ∀ r x, ¬emWitness (emQ d l) r w k x := by
  obtain ⟨F,hF⟩ := emStandard (76*D) (A:=emBasis) (by
    rw [show (fun a b : Fin 3 => Classical.propDecidable (a = b)) = instDecidableEqFin 3
      from Subsingleton.elim _ _]
    exact emBasis_det)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hF
  let n := F.sup fun c => univ.sup fun i => 82*(c i).natAbs
  have hn (c) (hc : c ∈ F) (i) : 82*(c i).natAbs ≤ 2^n := by
    have hh : 82*(c i).natAbs ≤ n :=
      (Finset.le_sup (f:=fun i => 82*(c i).natAbs) (mem_univ i)).trans
        (Finset.le_sup (f:=fun c => univ.sup fun i => 82*(c i).natAbs) hc)
    exact hh.trans Nat.lt_two_pow_self.le
  filter_upwards [eventually_ge_atTop ((N+26)*(2*D)),eventually_ge_atTop (48*(8*n+16))] with
    w hw hw' k l hk hk' hl hl' r x he
  obtain ⟨h,hh,hh',hh''⟩ := emLarge_scale hD hw hk
  have hu (i) : esArch (emPoint (emQ d l) r i) ≤ (2:ℝ)^(76*D*h) :=
    (emPoint_bound hd he (by omega) (by omega) i).trans (pow_le_pow_right₀ (by norm_num) hh')
  obtain ⟨c,hc,hc',h⟩ := hN h hh _ hu (emPoint_product hd he hh'')
  exact emNoRel hd hw' hl' hl (by nlinarith only [hk,hD]) hk' he hc' (hn c hc) h

lemma emLarge_at (hd : emTrip d) (hD : 1 ≤ D) :
    ∀ᶠ w : ℕ in atTop, ∀ k a : ℕ, (D+1)*w ≤ D*(2*k) → (d = 6 → 2*w ≤ 3*k) →
      16*a ≤ w → evAt (emB d) a w (w+k) := by
  filter_upwards [emLarge hd hD] with w hw k a hk hk' ha
  by_contra hb
  obtain ⟨r,x,he⟩ := emWitness_of hd hb
  exact hw k (a+w) hk hk' (by omega) (by omega) r x he

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {σ τ : Type} [Fintype σ] [Fintype τ] {w : σ → τ → ℤ}
  {T : Finset σ} {i j : σ}

def enLI (w : σ → τ → ℤ) (T : Finset σ) : Prop :=
  ∀ c : σ → ℤ, ∑ i ∈ T, (c i) • w i = 0 → ∀ i ∈ T, c i = 0

omit [Fintype σ] in
lemma enLI_card (h : enLI w T) : T.card ≤ Fintype.card τ := by
  have hh : LinearIndependent ℤ (fun i : T => w i.val) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    let c (i : σ) : ℤ := if hi : i ∈ T then g ⟨i,hi⟩ else 0
    have hc : ∑ i ∈ T, c i • w i = 0 := by
      rw [←sum_coe_sort T (fun i => c i • w i)]
      simpa only [c,dite_eq_left (Subtype.property _)] using hg
    simpa only [c,dite_eq_left i.property] using h c hc _ i.property
  simpa only [Fintype.card_coe,Module.finrank_pi] using hh.fintype_card_le_finrank

omit [Fintype τ] in
lemma enLI_maximal (w : σ → τ → ℤ) :
    ∃ T : Finset σ, enLI w T ∧ ∀ i ∉ T, ¬ enLI w (insert i T) := by
  have hn : (univ.filter (enLI w)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [enLI]⟩⟩
  obtain ⟨T,ht,hmax⟩ := Finset.exists_max_image _ Finset.card hn
  exact ⟨T,(mem_filter.mp ht).2,fun i hi hh =>
    (card_lt_card (ssubset_insert hi)).not_ge (hmax _ (mem_filter.mpr ⟨mem_univ _,hh⟩))⟩

lemma enLI_relation (h : enLI w T) (hi : i ∉ T) (hh : ¬ enLI w (insert i T)) :
    ∃ c : σ → ℤ, c i ≠ 0 ∧ (∀ j, i ≠ j → j ∉ T → c j = 0) ∧
      ∀ a : τ, ∑ j,c j * w j a = 0 := by
  unfold enLI at hh
  push Not at hh
  obtain ⟨c,hc,j,hj,hj'⟩ := hh
  have h₀ : c i ≠ 0 := by
    intro hz
    rw [sum_insert hi,hz,zero_smul,zero_add] at hc
    rcases mem_insert.mp hj with rfl|hj
    · exact hj' hz
    exact hj' (h c hc _ hj)
  refine ⟨fun j => if j ∈ insert i T then c j else 0,by simpa using h₀,?_,?_⟩
  · intro j hij hj
    exact ite_eq_right (by simp [hij.symm,hj])
  intro a
  have he := congrFun hc a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
  simp only [ite_mul,zero_mul,←sum_filter]
  rw [show univ.filter (fun x => x ∈ insert i T) = insert i T by ext; simp]
  exact he

lemma enLI_rows (h : enLI w T) (hh : ∀ i ∉ T, ¬ enLI w (insert i T)) (i : σ) :
    ∃ c : σ → ℤ, c i ≠ 0 ∧ (∀ j, i ≠ j → i ∈ T ∨ j ∉ T → c j = 0) ∧
      (i ∉ T → ∀ a : τ, ∑ j,c j * w j a = 0) := by
  by_cases hi : i ∈ T
  · exact ⟨fun j => if i=j then 1 else 0,by simp,
      fun j hj _ => ite_eq_right hj,fun hn => False.elim (hn hi)⟩
  obtain ⟨c,hc,hc',hc''⟩ := enLI_relation h hi (hh _ hi)
  exact ⟨c,hc,fun j hj he => hc' j hj (he.resolve_left hi),fun _ => hc''⟩

omit [Fintype τ] in
lemma enLI_det {A : Matrix σ σ ℤ} (ha : ∀ i, A i i ≠ 0)
    (hb : ∀ i j, i ≠ j → i ∈ T ∨ j ∉ T → A i j = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have inv (i) (hi : ∀ j, j ≠ i → A i j*x j = 0) : x i = 0 := by
    have hh : ∑ j,A i j*x j = 0 := congrFun he i
    rw [sum_eq_single i (fun j _ hj => hi j hj) (by simp)] at hh
    exact (mul_eq_zero.mp hh).resolve_left (ha i)
  have ht (i) (hi : i ∈ T) : x i = 0 :=
    inv i (fun j hj => by rw [hb i j hj.symm (Or.inl hi),zero_mul])
  apply hx
  ext i
  apply inv
  intro j hj
  by_cases ht' : j ∈ T
  · rw [ht j ht',mul_zero]
  rw [hb i j hj.symm (Or.inr ht'),zero_mul]

lemma enPivot (w : σ → τ → ℤ) :
    ∃ (T : Finset σ) (A : Matrix σ σ ℤ), T.card ≤ Fintype.card τ ∧ A.det ≠ 0 ∧
      ∀ i ∉ T, ∀ a : τ, ∑ j,A i j*w j a = 0 := by
  obtain ⟨T,ht,hm⟩ := enLI_maximal w
  choose c hc using enLI_rows ht hm
  exact ⟨T,Matrix.of c,enLI_card ht,
    enLI_det (T:=T) (fun i => (hc i).1) (fun i => (hc i).2.1),fun i => (hc i).2.2⟩

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {a b d D E K L J h p q n m t u v w i j k l : ℕ}
  {x y : ℝ} {S : Finset (Fin m)}

abbrev enWord (m : ℕ) := Fin m → Fin 3

def enSupport (I : enWord m) : Finset (Fin m) := univ.filter (fun i => I i ≠ 0)

def enWords (m d : ℕ) : Finset (enWord m) :=
  univ.filter (fun I => (enSupport I).card < d)

abbrev enIndex (m d : ℕ) := ↥(enWords m d) × (Fin 3 → Fin (m+1))

lemma enWord_card (m : ℕ) : Fintype.card (enWord m) = 3^m := by
  simp [enWord]

lemma enIndex_card (m d : ℕ) : Fintype.card (enIndex m d) = (enWords m d).card * (m+1)^3 := by
  simp [enIndex]

lemma enSupport_sum (x : ℝ) (m : ℕ) :
    ∑ I : enWord m,x^(enSupport I).card = (1+2*x)^m := by
  let f (i : Fin m) (j : Fin 3) := if j ≠ 0 then x else 1
  have hh (i : Fin m) : ∑ j : Fin 3, f i j = 1+2*x := by
    simp [f,Fin.sum_univ_three]
    ring
  calc _
    _ = ∑ I : enWord m, ∏ i, f i (I i) := by
      apply Finset.sum_congr rfl
      intro I _
      rw [←prod_const,enSupport,prod_filter]
    _ = ∏ i, ∑ j : Fin 3, f i j := (Fintype.prod_sum f).symm
    _ = (1+2*x)^m := by simp [hh]

lemma enWords_bound (hx : 0 < x) (hx' : x ≤ 1) (m d : ℕ) :
    ((enWords m d).card:ℝ)*x^d ≤ (1+2*x)^m := by
  rw [←nsmul_eq_mul,←sum_const,←enSupport_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (enWords m d))
    (fun _ _ _ => by positivity))
  exact Finset.sum_le_sum (fun I hi => pow_le_pow_of_le_one hx.le hx' (show (enSupport I).card < d from (mem_filter.mp hi).2).le)

lemma enIndex_bound (hx : 0 < x) (hx' : x ≤ 1) (m d : ℕ) :
    (Fintype.card (enIndex m d):ℝ)*x^d ≤ ((m:ℝ)+1)^3*(1+2*x)^m := by
  rw [enIndex_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,mul_comm _ ((_+1)^3),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (enWords_bound hx hx' _ _) (by positivity)

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {a b d D E K L J h p q n m t u v w i j k l : ℕ}
  {x y : ℝ} {S : Finset (Fin m)}

open Topology

lemma enLeft {f : ℝ → ℝ} (hf : HasDerivAt f y 1) (hy : 0 < y) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ f x < f 1 := by
  have hh : ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1 := self_mem_nhdsWithin
  have hu := (hf.tendsto_slope.eventually (eventually_gt_nhds hy)).filter_mono
    (nhdsLT_le_nhdsNE 1)
  have hl := (eventually_gt_nhds (by norm_num : (0:ℝ)<1)).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Iio 1))
  obtain ⟨x,hx,hx',he⟩ := (hl.and (hh.and hu)).exists
  rw [slope_def_field] at he
  exact ⟨x,hx,hx',sub_neg.mp (by simpa using
    (lt_div_iff_of_neg (sub_neg.mpr hx')).mp he)⟩

lemma enRatio (hm : 3*d < 2*m) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (1+2*x)^m < 3^m*x^d := by
  let f (x : ℝ) := (1+2*x)^m - 3^m*x^d
  have h₀ : HasDerivAt (fun x : ℝ => 1+2*x) 2 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).const_mul 2).const_add 1
  have hf : HasDerivAt f ((m:ℝ)*3^(m-1)*2 - 3^m*d) 1 := by
    convert (h₀.pow m).sub (((hasDerivAt_id' (1:ℝ)).pow d).const_mul (3^m)) using 1
    norm_num
  have hp : (0:ℝ) < (m:ℝ)*3^(m-1)*2 - 3^m*d := by
    rw [show (3:ℝ)^m = 3^(m-1)*3 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
    have h : (0:ℝ) < 2*m-3*d := sub_pos.mpr (by exact_mod_cast hm)
    linarith only [mul_pos (show (0:ℝ) < 3^(m-1) by positivity) h]
  obtain ⟨x,hx,hx',he⟩ := enLeft hf hp
  have hh : f 1 = 0 := by norm_num [f]
  rw [hh] at he
  exact ⟨x,hx,hx',sub_neg.mp he⟩

lemma enRate {z : ℝ} (hz : 0 < z) (hz' : z < 1) (C m : ℕ) :
    ∀ᶠ n : ℕ in atTop, (C:ℝ)*(m*n+1)^3*z^n ≤ 1 := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 3 hz.le hz').const_mul
    ((C:ℝ)*(m+1)^3)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))]
    with n hn h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  apply le_trans _ h.le
  calc _
    _ ≤ (C:ℝ)*((m+1)*(n:ℝ))^3*z^n := by gcongr; nlinarith
    _ = _ := by ring

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {a b d D E K L J h p q n m t u v w i j k l : ℕ}
  {x y : ℝ} {S : Finset (Fin m)}

lemma enIndex_few (hm : 3*d < 2*m) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      C*Fintype.card (enIndex (m*n) (d*n)) ≤ Fintype.card (enWord (m*n)) := by
  obtain ⟨x,hx,hx',he⟩ := enRatio hm
  let z := (1+2*x)^m / (3^m*x^d)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z < 1 := (div_lt_one (by positivity)).mpr he
  filter_upwards [enRate hz hz' C m] with n hn
  unfold z at hn
  rw [div_pow,←mul_div_assoc,div_le_one (by positivity),mul_pow,←pow_mul,←pow_mul,←pow_mul] at hn
  rw [enWord_card]
  have hi := enIndex_bound hx hx'.le (m*n) (d*n)
  rw [Nat.cast_mul] at hi
  have hh : (C:ℝ)*Fintype.card (enIndex (m*n) (d*n)) ≤ 3^(m*n) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < x^(d*n) by positivity)
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans
    rwa [←mul_assoc]
  exact_mod_cast hh

lemma enDimension_aux {N : ℕ} (hn : 4 ≤ n) (hk : (8*D+2)*K ≤ N) :
    2*D*((6*D+2)*n+2)*N ≤ (3*D+1)*((4*D+1)*n)*(N-K) := by
  have hk' : K ≤ N := by nlinarith
  have hu := Nat.mul_le_mul_left ((3*D+1)*n) hk
  have hv : 8*D ≤ (3*D+1)*n := by nlinarith
  have hw := Nat.mul_le_mul_right N hv
  have he : N-K+K = N := Nat.sub_add_cancel hk'
  have he' := congrArg (fun z => 2*((3*D+1)*((4*D+1)*n))*z) he
  linarith only [hu,hw,he']

def enDimension (D m d : ℕ) : Prop :=
  ∀ K : ℕ, K ≤ Fintype.card (enIndex m d) →
    2*D*(m+2)*Fintype.card (enWord m) ≤
      (3*D+1)*d*(Fintype.card (enWord m)-K)

lemma enDimension_exists (D : ℕ) : ∃ m d : ℕ, enDimension D m d := by
  have hu := enIndex_few (by omega : 3*(4*D+1) < 2*(6*D+2)) (8*D+2)
  obtain ⟨n,hn,hh⟩ := ((eventually_ge_atTop 4).and hu).exists
  exact ⟨(6*D+2)*n,(4*D+1)*n,fun _ h =>
    enDimension_aux hn ((Nat.mul_le_mul_left _ h).trans hh)⟩

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {a b d D E K L J h p q n m t u v w i j k l : ℕ}
  {x y : ℝ} {S : Finset (Fin m)}

variable {I : enWord m} {t₀ : enIndex m d} {c : enWord m → ℤ}
  {F : Fin m → Fin 3 → ℝ} {Q : Fin 3 → ℝ} {A : Fin m → ℝ}

def enColor (S : Finset (Fin m)) (I : enWord m) : enWord m :=
  fun i => if i ∈ S then I i else 0

def enCount (S : Finset (Fin m)) (I : enWord m) (b : Fin 3) : Fin (m+1) :=
  ⟨((univ \ S).filter (fun i => I i = b)).card,
    Nat.lt_succ_of_le ((card_le_univ _).trans (Fintype.card_fin m).le)⟩

lemma enColor_subset (S : Finset (Fin m)) (I : enWord m) :
    enSupport (enColor S I) ⊆ S := by
  intro i hi
  by_contra hn
  exact (mem_filter.mp hi).2 (ite_eq_right hn)

def enTag (hs : S.card < d) (I : enWord m) : enIndex m d :=
  (⟨enColor S I,mem_filter.mpr ⟨mem_univ _,(card_le_card (enColor_subset S I)).trans_lt hs⟩⟩,
    enCount S I)

def enMask (t₀ : enIndex m d) := enSupport t₀.1.val

def enTest (I : enWord m) (t₀ : enIndex m d) : ℤ :=
  if enColor (enMask t₀) I = t₀.1.val ∧ enCount (enMask t₀) I = t₀.2 then 1 else 0

lemma enTag_test (hs : S.card < d) (ht : enMask t₀ = S) (I : enWord m) :
    enTest I t₀ = if enTag hs I = t₀ then 1 else 0 := by
  rw [enTest,ht]
  simp only [enTag,Prod.mk.injEq,Prod.ext_iff,Subtype.ext_iff]

noncomputable def enTerm (F : Fin m → Fin 3 → ℝ) (A : Fin m → ℝ) (Q : Fin 3 → ℝ)
    (S : Finset (Fin m)) (I : enWord m) :=
  (∏ i ∈ S,F i (I i)) * ∏ i ∈ univ \ S,A i*Q (I i)

lemma enTag_zero (hF : ∀ i,F i 0 = 0) (hs : S.card < d) (ht : enTag hs I = t₀)
    (hne : enMask t₀ ≠ S) : enTerm F A Q S I = 0 := by
  rw [←ht] at hne
  have hh : ¬S ⊆ enSupport (enColor S I) :=
    fun hu => hne (Subset.antisymm (enColor_subset S I) hu)
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hh
  have he : I i = 0 := by simpa [enSupport,enColor,hi] using hi'
  rw [enTerm,Finset.prod_eq_zero hi (by rw [he,hF]),zero_mul]

lemma enTag_term (hs : S.card < d) (ht : enTag hs I = t₀) :
    enTerm F A Q S I =
      (∏ i ∈ S,F i (t₀.1.val i)) *
        ((∏ i ∈ univ \ S,A i)*∏ b : Fin 3,Q b^(t₀.2 b).val) := by
  rw [←ht,enTerm,Finset.prod_mul_distrib]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [enTag,enColor,hi]
  rw [←Finset.prod_fiberwise' (univ \ S) I Q]
  simp only [enTag,enCount,Finset.prod_const]

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {a b d D E K L J h p q n m t u v w i j k l : ℕ}
  {x y : ℝ} {S : Finset (Fin m)}

variable {I : enWord m} {t₀ : enIndex m d} {c : enWord m → ℤ}
  {F : Fin m → Fin 3 → ℝ} {Q : Fin 3 → ℝ} {A : Fin m → ℝ}

lemma enLow_zero (hF : ∀ i,F i 0 = 0)
    (hc : ∀ t : enIndex m d, ∑ I,c I*enTest I t = 0) (hs : S.card < d) :
    ∑ I : enWord m,(c I:ℝ)*enTerm F A Q S I = 0 := by
  rw [←sum_fiberwise _ (enTag hs)]
  apply sum_eq_zero
  intro t _
  by_cases ht : enMask t = S
  · have hh := hc t
    simp only [enTag_test hs ht,mul_ite,mul_one,mul_zero,←sum_filter] at hh
    let V := univ.filter (fun I : enWord m => enTag hs I = t)
    have h₀ : ∑ I ∈ V,(c I:ℝ) = 0 := by exact_mod_cast hh
    let z := (∏ i ∈ S,F i (t.1.val i)) *
      ((∏ i ∈ univ \ S,A i)*∏ b : Fin 3,Q b^(t.2 b).val)
    calc ∑ I ∈ V,(c I:ℝ)*enTerm F A Q S I
      _ = ∑ I ∈ V,(c I:ℝ)*z := Finset.sum_congr rfl fun I hI =>
        congrArg ((c I:ℝ)*·) (enTag_term hs (mem_filter.mp hI).2)
      _ = 0 := by rw [←sum_mul,h₀,zero_mul]
  exact sum_eq_zero fun I hI => by rw [enTag_zero hF hs (mem_filter.mp hI).2 ht,mul_zero]

def enTensor (X : Fin m → Fin 3 → ℤ) (I : enWord m) : ℤ := ∏ i,X i (I i)

noncomputable def enError (X : Fin m → Fin 3 → ℤ) (A : Fin m → ℝ) (Q : Fin 3 → ℝ)
    (i : Fin m) (b : Fin 3) : ℝ := X i b - A i*Q b

lemma enTensor_expand (X : Fin m → Fin 3 → ℤ) (A : Fin m → ℝ) (Q : Fin 3 → ℝ)
    (I : enWord m) :
    (enTensor X I:ℝ) = ∑ S ∈ (univ : Finset (Fin m)).powerset,
      enTerm (enError X A Q) A Q S I := by
  unfold enTerm
  rw [←Finset.prod_add (fun i => enError X A Q i (I i)) (fun i => A i*Q (I i))]
  simp only [enTensor,Int.cast_prod,enError,sub_add_cancel]

lemma enTensor_dot (X : Fin m → Fin 3 → ℤ) (A : Fin m → ℝ) (Q : Fin 3 → ℝ)
    (c : enWord m → ℤ) :
    ((c ⬝ᵥ enTensor X : ℤ):ℝ) =
      ∑ S ∈ (univ : Finset (Fin m)).powerset,
        ∑ I : enWord m, (c I:ℝ)*enTerm (enError X A Q) A Q S I := by
  simp only [dotProduct,Int.cast_sum,Int.cast_mul,enTensor_expand X A Q,Finset.mul_sum]
  exact sum_comm

def enGood {σ : Type} [Fintype σ] (M : Matrix σ σ ℤ) : Prop := M.det ≠ 0

def enMin (T : Finset (enWord m)) (d : ℕ) (I : enWord m) := if I ∈ T then 0 else d

lemma enChange (m d : ℕ) :
    ∃ (T : Finset (enWord m)) (M : Matrix (enWord m) (enWord m) ℤ),
      T.card ≤ Fintype.card (enIndex m d) ∧ enGood M ∧
      ∀ I : enWord m, ∀ F : Fin m → Fin 3 → ℝ, (∀ i,F i 0 = 0) →
      ∀ A : Fin m → ℝ, ∀ Q : Fin 3 → ℝ, ∀ S : Finset (Fin m),
        S.card < enMin T d I → ∑ J : enWord m,(M I J:ℝ)*enTerm F A Q S J = 0 := by
  obtain ⟨T,M,ht,hm,he⟩ := enPivot (enTest (m:=m) (d:=d))
  refine ⟨T,M,ht,hm,?_⟩
  intro I F hf A Q S hs
  unfold enMin at hs
  split at hs
  · omega
  next h => exact enLow_zero hf (he I h) hs

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {a b d D E K L J h p q n m t u v w i j k l : ℕ}
  {x y : ℝ} {S : Finset (Fin m)}

variable {I : enWord m} {t₀ : enIndex m d} {c : enWord m → ℤ}
  {F : Fin m → Fin 3 → ℝ} {Q : Fin 3 → ℝ} {A : Fin m → ℝ}

variable {X Z : Fin m → Fin 3 → ℤ}

structure enRow (K w k : ℕ) (Q : Fin 3 → ℝ) (X Z : Fin 3 → ℤ) (A : ℝ) : Prop where
  small : egSmall emPlace K 1 w X
  unit : ∀ i, egBill emPlace (Z i) = 1
  dvd : ∀ i, Z i ∣ X i
  center : (X 0:ℝ) = A*Q 0
  main : ∀ i j, |A*Q i| ≤ (2:ℝ)^(20+w)*esArch (Z j)
  err : ∀ i j, (2:ℝ)^(w+k)*|X i-A*Q i| ≤ (2:ℝ)^(20+w)*esArch (Z j)

def enRows (K w k : ℕ) (Q : Fin 3 → ℝ) (X Z : Fin m → Fin 3 → ℤ) (A : Fin m → ℝ) : Prop :=
  ∀ i, enRow K w k Q (X i) (Z i) (A i)

lemma enRows.small (he : enRows K w k Q X Z A) : egSmall emPlace (K*m) m w (enTensor X) := by
  constructor
  · intro I
    rw [enTensor,AbsoluteValue.map_prod]
    apply (prod_le_prod₀ (s:=univ) (fun _ _ => esArch.nonneg _) (fun i _ =>
      (he i).small.1 (I i))).trans
    rw [prod_const,card_univ,Fintype.card_fin,←pow_mul,mul_right_comm K]
  intro I
  rw [enTensor,egBill_product]
  apply (prod_le_prod₀ (s:=univ) (fun _ _ => egBill_nonneg _ _) (fun i _ =>
    (he i).small.2 (I i))).trans
  rw [prod_const,card_univ,Fintype.card_fin,one_mul,←pow_mul,mul_comm w]

lemma enRows.unit (he : enRows K w k Q X Z A) (I : enWord m) :
    egBill emPlace (enTensor Z I) = 1 := by
  rw [enTensor,egBill_product]
  exact prod_eq_one fun i _ => (he i).unit _

lemma enRows.dvd (he : enRows K w k Q X Z A) (I : enWord m) :
    enTensor Z I ∣ enTensor X I :=
  prod_dvd_prod_of_dvd _ _ (fun i _ => (he i).dvd _)

lemma enRows.center (he : enRows K w k Q X Z A) : ∀ i,enError X A Q i 0 = 0 :=
  fun i => sub_eq_zero.mpr (he i).center

lemma enRows.term (he : enRows K w k Q X Z A) (S : Finset (Fin m)) (I J : enWord m) :
    (2:ℝ)^((w+k)*S.card) * |enTerm (enError X A Q) A Q S I| ≤
      (2:ℝ)^((20+w)*m) * esArch (enTensor Z J) := by
  let R (i : Fin m) := (2:ℝ)^(20+w)*esArch (Z i (J i))
  have h₀ (i : Fin m) : 0 ≤ R i := mul_nonneg (by positivity) (esArch.nonneg _)
  have h₁ : ∏ i ∈ S,(2:ℝ)^(w+k)*|enError X A Q i (I i)| ≤ ∏ i ∈ S,R i :=
    prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => (he i).err _ _)
  have h₂ : ∏ i ∈ univ \ S, |A i*Q (I i)| ≤ ∏ i ∈ univ \ S,R i :=
    prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => (he i).main _ _)
  have hh := mul_le_mul h₂ h₁ (prod_nonneg fun _ _ => by positivity)
    (prod_nonneg fun i _ => h₀ i)
  rw [prod_sdiff (subset_univ S),prod_mul_distrib,prod_const,←pow_mul] at hh
  have hh' : (∏ i,R i) = (2:ℝ)^((20+w)*m) * esArch (enTensor Z J) := by
    unfold R
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul,
      enTensor,AbsoluteValue.map_prod]
  rw [hh'] at hh
  rw [enTerm,abs_mul,Finset.abs_prod,Finset.abs_prod]
  apply le_trans _ hh
  exact le_of_eq (by ring)

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {a b d D E K L J h p q n m t u v w i j k l : ℕ}
  {x y : ℝ} {S : Finset (Fin m)}

variable {I : enWord m} {t₀ : enIndex m d} {c : enWord m → ℤ}
  {F : Fin m → Fin 3 → ℝ} {Q : Fin 3 → ℝ} {A : Fin m → ℝ}

variable {X Z : Fin m → Fin 3 → ℤ}

lemma enRows.term_sum (he : enRows K w k Q X Z A) (S : Finset (Fin m)) (J : enWord m)
    (c : enWord m → ℤ)
    (hc : S.card < d → ∑ I : enWord m, (c I:ℝ)*enTerm (enError X A Q) A Q S I = 0) :
    (2:ℝ)^((w+k)*d) * |∑ I : enWord m, (c I:ℝ)*enTerm (enError X A Q) A Q S I| ≤
      (∑ I : enWord m, |(c I:ℝ)|) * ((2:ℝ)^((20+w)*m) * esArch (enTensor Z J)) := by
  by_cases hs : S.card < d
  · rw [hc hs,abs_zero,mul_zero]
    exact mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
      (mul_nonneg (by positivity) (esArch.nonneg _))
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro I _
  rw [abs_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.mul_le_mul_left _ (le_of_not_gt hs))) (abs_nonneg _)).trans (he.term S I J)

lemma enRows.arch (he : enRows K w k Q X Z A) (J : enWord m)
    (c : enWord m → ℤ)
    (hc : ∀ S : Finset (Fin m), S.card < d →
      ∑ I : enWord m, (c I:ℝ)*enTerm (enError X A Q) A Q S I = 0)
    (hh : (2:ℝ)^(21*m) * (∑ I : enWord m, |(c I:ℝ)|) ≤ 2^h) :
    esArch (c ⬝ᵥ enTensor X) ≤
      esArch (enTensor Z J)*((2:ℝ)^(h+w*m) / 2^((w+k)*d)) := by
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),esArch_val,enTensor_dot X A Q,mul_comm]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [mul_sum]
  apply (sum_le_card_nsmul _ _ _ (fun S _ => he.term_sum S J c (hc S))).trans
  rw [nsmul_eq_mul,card_powerset,card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  have h₀ := mul_le_mul_of_nonneg_right hh
    (mul_nonneg (show (0:ℝ) ≤ 2^(w*m) by positivity) (esArch.nonneg (enTensor Z J)))
  apply le_trans _ (h₀.trans (le_of_eq (by rw [pow_add]; ring)))
  have h₁ : (2:ℝ)^m * 2^((20+w)*m) = 2^(21*m)*2^(w*m) := by
    rw [←pow_add,←pow_add]
    exact congrArg (fun i => (2:ℝ)^i) (by ring)
  apply le_of_eq
  linear_combination (∑ I : enWord m, |(c I:ℝ)|)*esArch (enTensor Z J) * h₁

lemma enArch_uniform (M : Matrix (enWord m) (enWord m) ℤ) :
    ∃ h : ℕ, ∀ I, (2:ℝ)^(21*m) * (∑ J, |(M I J:ℝ)|) ≤ 2^h := by
  have hh (I : enWord m) : ∀ᶠ h : ℕ in atTop,
      (2:ℝ)^(21*m) * (∑ J, |(M I J:ℝ)|) ≤ 2^h :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop _)
  exact (eventually_all.mpr hh).exists

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {a b d D E K L J h p q n m t u v w i j k l : ℕ}
  {x y : ℝ} {S : Finset (Fin m)}

variable {I : enWord m} {t₀ : enIndex m d} {c : enWord m → ℤ}
  {F : Fin m → Fin 3 → ℝ} {Q : Fin 3 → ℝ} {A : Fin m → ℝ}

variable {X Z : Fin m → Fin 3 → ℤ}

lemma enMin_sum (T : Finset (enWord m)) (d : ℕ) :
    ∑ I,enMin T d I = d*(Fintype.card (enWord m)-T.card) := by
  have he : univ.filter (fun I => I ∉ T) = univ \ T := by ext; simp
  simp only [enMin,Finset.sum_ite,sum_const_zero,zero_add,sum_const,smul_eq_mul,he,
    card_sdiff_of_subset (subset_univ T),card_univ]
  ring

lemma enBudget {N t : ℕ} (hD : 1 ≤ D) (hw : h ≤ w) (hN : 1 ≤ N)
    (hk : (D+1)*w ≤ D*(2*k))
    (hd : 2*D*(m+2)*N ≤ (3*D+1)*t) :
    w+(h+w*m)*N ≤ (w+k)*t := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D by omega)
  have he : w+(h+w*m)*N ≤ (m+2)*N*w := by
    have hu := Nat.mul_le_mul_right N hw
    nlinarith
  have hh : (3*D+1)*w ≤ 2*D*(w+k) := by nlinarith
  apply (Nat.mul_le_mul_left (2*D) he).trans
  linarith only [Nat.mul_le_mul_right w hd,Nat.mul_le_mul_right t hh]

lemma enMin_product {T : Finset (enWord m)} (hD : 1 ≤ D) (hw : h ≤ w)
    (hk : (D+1)*w ≤ D*(2*k)) (hd : enDimension D m d)
    (ht : T.card ≤ Fintype.card (enIndex m d)) :
    (2:ℝ)^w * (∏ I : enWord m,
      ((2:ℝ)^(h+w*m)/2^((w+k)*enMin T d I))) ≤ 1 := by
  rw [prod_div_distrib,←mul_div_assoc,div_le_one (by positivity),prod_const,card_univ,
    ←pow_mul,←pow_add,prod_pow_eq_pow_sum,←Finset.mul_sum,enMin_sum]
  apply pow_le_pow_right₀ (by norm_num)
  exact enBudget hD hw (by rw [enWord_card]; exact Nat.pow_pos (by decide)) hk
    (by simpa only [mul_assoc] using hd _ ht)

lemma enRows.product {T : Finset (enWord m)}
    (he : enRows K w k Q X Z A) (M : Matrix (enWord m) (enWord m) ℤ)
    (hc : ∀ I, ∀ S : Finset (Fin m), S.card < enMin T d I →
      ∑ J : enWord m, (M I J:ℝ)*enTerm (enError X A Q) A Q S J = 0)
    (hh : ∀ I,(2:ℝ)^(21*m) * (∑ J, |(M I J:ℝ)|) ≤ 2^h)
    (hD : 1 ≤ D) (hw : h ≤ w) (hk : (D+1)*w ≤ D*(2*k)) (hd : enDimension D m d)
    (ht : T.card ≤ Fintype.card (enIndex m d)) :
    (2:ℝ)^w * esProd emPlace (emMap M) (enTensor X) ≤ 1 := by
  apply le_trans _ (enMin_product hD hw hk hd ht)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact emMap_upper M he.unit he.dvd (fun _ => by positivity) (fun I =>
    he.arch I (M I) (hc I) (hh I))

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {a b d D E K L J h p q n m t u v w i j k l : ℕ}
  {x y : ℝ} {S : Finset (Fin m)}

variable {I : enWord m} {t₀ : enIndex m d} {c : enWord m → ℤ}
  {F : Fin m → Fin 3 → ℝ} {Q : Fin 3 → ℝ} {A : Fin m → ℝ}

variable {X Z : Fin m → Fin 3 → ℤ}

lemma enFree_product {σ : Type} [Fintype σ] {M : Matrix σ σ ℤ} (hm : enGood M)
    (K d : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ x : σ → ℤ, egSmall emPlace K d w x →
      egFar emPlace (Fintype.card σ) d w x →
        1 < (2:ℝ)^w * esProd emPlace (emMap M) x :=
  egFree_product emPlaces K d _ (emMap_det hm)

def enIncompatible (D m : ℕ) : Prop :=
  ∀ K : ℕ, ∀ᶠ w : ℕ in atTop, ∀ k : ℕ, (D+1)*w ≤ D*(2*k) →
  ∀ (Q : Fin 3 → ℝ) (X Z : Fin m → Fin 3 → ℤ) (A : Fin m → ℝ),
    enRows K w k Q X Z A → egFar emPlace (Fintype.card (enWord m)) m w (enTensor X) → False

lemma enIncompatible_of (hd : enDimension D m d) (hD : 1 ≤ D) : enIncompatible D m := by
  obtain ⟨T,M,ht,hm,hc⟩ := enChange m d
  obtain ⟨h,hh⟩ := enArch_uniform M
  intro K
  filter_upwards [enFree_product hm (K*m) m,eventually_ge_atTop h] with w h₀ hw k hk Q X Z A he hf
  exact (h₀ _ he.small hf).not_ge (he.product M
    (fun I => hc I _ he.center A Q) hh hD hw hk hd ht)

theorem enIncompatible_exists (hD : 1 ≤ D) :
    ∃ m : ℕ, enIncompatible D m := by
  obtain ⟨m,d,hd⟩ := enDimension_exists D
  exact ⟨m,enIncompatible_of hd hD⟩

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r P Z : Fin 3 → ℕ} {c : Fin 3 → ℤ}

def eoPower (d t l : ℕ) (i : Fin 3) : ℕ :=
  emRad d i ^ (epfQIdx (emRad d i) (max t l)-epfQIdx (emRad d i) (min t l))

def eoScale (d t l : ℕ) : Fin 3 → ℕ :=
  if t ≤ l then emScale (eoPower d t l) else eoPower d t l

lemma eoPower_eq (d t l : ℕ) (i : Fin 3) :
    emQ d (max t l) i = emQ d (min t l) i * eoPower d t l i :=
  epfQ_ratio _ (min_le_max (a:=t) (b:=l))

lemma eoPower_pos (hd : emTrip d) (t l : ℕ) (i : Fin 3) : 0 < eoPower d t l i :=
  Nat.pow_pos (by have := (hd.radix i).1; omega)

lemma eoPower_bill (hd : emTrip d) (t l : ℕ) (i : Fin 3) :
    egBill emPlace (eoPower d t l i) = 1 :=
  egBill_power (emBill hd i) _

lemma eoDist (t l : ℕ) : max t l - min t l = Nat.dist t l := by
  unfold Nat.dist
  omega

lemma eoPower_bound (hd : emTrip d) (hl : 1 ≤ Nat.dist t l) (i : Fin 3) :
    eoPower d t l i ≤ 2^(8*Nat.dist t l) := by
  have hh := Nat.mul_le_mul_right (eoPower d t l i) (emQ_size hd (min t l) i).1
  rw [←eoPower_eq] at hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (min t l))
  apply (hh.trans (emQ_size hd (max t l) i).2).trans
  apply (Nat.mul_le_mul_right (2^max t l) (show 81 ≤ 2^7 by decide)).trans
  rw [←pow_add,←pow_add,←eoDist]
  rw [←eoDist] at hl
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma eoScale_pos (hd : emTrip d) (t l : ℕ) (i : Fin 3) : 0 < eoScale d t l i := by
  unfold eoScale
  split
  · exact emScale_pos (eoPower_pos hd t l) i
  exact eoPower_pos hd t l i

lemma eoScale_bill (hd : emTrip d) (t l : ℕ) (i : Fin 3) :
    egBill emPlace (eoScale d t l i) = 1 := by
  unfold eoScale
  split
  · exact emScale_bill (eoPower_bill hd t l) i
  exact eoPower_bill hd t l i

lemma eoScale_bound (hd : emTrip d) (hl : 1 ≤ Nat.dist t l) (i : Fin 3) :
    eoScale d t l i ≤ 2^(16*Nat.dist t l) := by
  unfold eoScale
  split
  · apply (emScale_upper (eoPower_bound hd hl) _).trans
    rw [←pow_add,show 8*Nat.dist t l + 8*Nat.dist t l = 16*Nat.dist t l by omega]
  exact (eoPower_bound hd hl i).trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma eoScale_align (d t l : ℕ) :
    ∃ R : ℕ, ∀ i, eoScale d t l i * emQ d l i = R * emQ d t i := by
  by_cases ht : t ≤ l
  · let P := eoPower d t l
    refine ⟨P 0*P 1*P 2,?_⟩
    intro i
    have hh := eoPower_eq d t l i
    rw [max_eq_right ht,min_eq_left ht] at hh
    rw [eoScale,ite_eq_left ht,hh,mul_comm (emQ d t i),←mul_assoc,emScale_eq]
  refine ⟨1,?_⟩
  intro i
  have hh := eoPower_eq d t l i
  rw [max_eq_left (le_of_not_ge ht),min_eq_right (le_of_not_ge ht)] at hh
  rw [eoScale,ite_eq_right ht,one_mul,hh,mul_comm]

lemma eoQ_ratio (hd : emTrip d) (t : ℕ) (i j : Fin 3) : emQ d t i ≤ 81*emQ d t j :=
  (emQ_size hd t i).2.trans (Nat.mul_le_mul_left _ (emQ_size hd t j).1)

lemma eoScale_ratio (hd : emTrip d) (t l : ℕ) (i j : Fin 3) :
    eoScale d t l i ≤ 81*81*eoScale d t l j := by
  obtain ⟨R,hR⟩ := eoScale_align d t l
  apply Nat.le_of_mul_le_mul_right _ (emQ_pos hd l i)
  rw [hR]
  apply (Nat.mul_le_mul_left R (eoQ_ratio hd t i j)).trans
  rw [mul_left_comm R 81,←hR]
  apply (Nat.mul_le_mul_left 81 (Nat.mul_le_mul_left _ (eoQ_ratio hd l j i))).trans
  exact le_of_eq (by ring)

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r P Z : Fin 3 → ℕ} {c : Fin 3 → ℤ}

def eoX (d t l : ℕ) (r : Fin 3 → ℕ) (i : Fin 3) : ℤ :=
  (eoScale d t l i:ℤ)*r i

def eoZ (d t l : ℕ) (i : Fin 3) : ℤ := eoScale d t l i

noncomputable def eoA (d t l : ℕ) (r : Fin 3 → ℕ) : ℝ :=
  (eoX d t l r 0:ℝ)/emQ d t 0

noncomputable def eoQ (d t : ℕ) (i : Fin 3) : ℝ := emQ d t i

lemma eoZ_arch (d t l : ℕ) (j : Fin 3) :
    esArch (eoZ d t l j) = eoScale d t l j := by
  rw [eoZ,esArch_natAbs,Int.natAbs_natCast]

lemma eoQ_pos (hd : emTrip d) (t : ℕ) (i : Fin 3) : 0 < eoQ d t i :=
  Nat.cast_pos.mpr (emQ_pos hd _ _)

lemma eoA_eq (hd : emTrip d) (t l : ℕ) (r : Fin 3 → ℕ) :
    (eoX d t l r 0:ℝ) = eoA d t l r * eoQ d t 0 :=
  (div_mul_cancel₀ _ (eoQ_pos hd _ _).ne').symm

lemma eoQ_control (hd : emTrip d) (t : ℕ) (i : Fin 3) (y : ℝ) :
    |y * eoQ d t i| ≤ 81 * |y * eoQ d t 0| := by
  have hh : eoQ d t i ≤ 81*eoQ d t 0 := by
    unfold eoQ
    exact_mod_cast eoQ_ratio hd t i 0
  rw [abs_mul,abs_mul,abs_of_pos (eoQ_pos hd t i),abs_of_pos (eoQ_pos hd t 0),
    mul_left_comm (81:ℝ)]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

lemma eoAligned (hw : emWitness (emQ d l) r w k x) (t : ℕ) :
    ∃ y : ℝ, ∀ i, (2:ℝ)^k * |(eoX d t l r i:ℝ)-y*eoQ d t i| ≤ eoScale d t l i := by
  obtain ⟨R,hR⟩ := eoScale_align d t l
  refine ⟨R*x,?_⟩
  intro i
  have hh : (eoX d t l r i:ℝ) - R*x*eoQ d t i =
      eoScale d t l i * ((r i:ℝ)-emQ d l i*x) := by
    have hh' : (eoScale d t l i:ℝ)*emQ d l i = (R:ℝ)*emQ d t i := by exact_mod_cast hR i
    unfold eoQ eoX
    push_cast
    linarith only [congrArg (·*x) hh']
  rw [hh,abs_mul,Nat.abs_cast,mul_left_comm,abs_sub_comm]
  exact mul_le_of_le_one_right (by positivity) (hw.near i)

lemma eoError (hd : emTrip d) (hw : emWitness (emQ d l) r w k x) (t : ℕ) (i j : Fin 3) :
    (2:ℝ)^(w+k)*|(eoX d t l r i:ℝ)-eoA d t l r*eoQ d t i| ≤
      (2:ℝ)^(20+w)*esArch (eoZ d t l j) := by
  obtain ⟨y,hy⟩ := eoAligned hw t
  let a := eoA d t l r
  let q := eoQ d t
  let z := eoX d t l r
  have h₀ : (2:ℝ)^k*|(a-y)*q i| ≤ 81*eoScale d t l 0 := by
    have hh := hy 0
    rw [eoA_eq hd,←sub_mul] at hh
    apply (mul_le_mul_of_nonneg_left (eoQ_control hd t i (a-y)) (by positivity)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  have he : |(z i:ℝ)-a*q i| ≤ |(z i:ℝ)-y*q i|+|(a-y)*q i| := by
    rw [sub_mul,abs_sub_comm (a*q i)]
    exact abs_sub_le _ _ _
  have hu := mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^k by positivity)
  rw [mul_add] at hu
  have hh := hu.trans (add_le_add (hy i) h₀)
  have hh' : (eoScale d t l i:ℝ)+81*eoScale d t l 0 ≤ 2^20*(eoScale d t l j:ℝ) := by
    exact_mod_cast (show eoScale d t l i+81*eoScale d t l 0 ≤ 2^20*eoScale d t l j by
      linarith only [eoScale_ratio hd t l i j,eoScale_ratio hd t l 0 j,Nat.zero_le (eoScale d t l j)])
  rw [pow_add,pow_add,eoZ_arch,mul_assoc,mul_comm _ ((2:ℝ)^w),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh.trans hh') (by positivity)

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r P Z : Fin 3 → ℕ} {c : Fin 3 → ℤ}

lemma eoX_nonzero (hd : emTrip d) (hw : emWitness (emQ d l) r w k x) (t : ℕ) (i : Fin 3) :
    eoX d t l r i ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (eoScale_pos hd t l i).ne')
    (by exact_mod_cast (hw.pos i).ne')

lemma eoX_arch (d t l : ℕ) (r : Fin 3 → ℕ) (i : Fin 3) :
    esArch (eoX d t l r i) = (eoScale d t l i:ℝ)*r i := by
  rw [eoX,AbsoluteValue.map_mul,esArch_natAbs,esArch_natAbs,Int.natAbs_natCast,Int.natAbs_natCast]

lemma eoMain (hd : emTrip d) (hw : emWitness (emQ d l) r w k x) (t : ℕ) (i j : Fin 3) :
    |eoA d t l r*eoQ d t i| ≤ (2:ℝ)^(20+w)*esArch (eoZ d t l j) := by
  apply (eoQ_control hd t i _).trans
  rw [←eoA_eq hd,←esArch_val,eoX_arch,eoZ_arch]
  have hh : 81*eoScale d t l 0 ≤ 2^20*eoScale d t l j := by
    linarith only [eoScale_ratio hd t l 0 j,Nat.zero_le (eoScale d t l j)]
  rw [pow_add,mul_right_comm _ ((2:ℝ)^w),←mul_assoc]
  exact_mod_cast Nat.mul_le_mul hh (hw.bound 0)

lemma eoX_small (hd : emTrip d) (hw : emWitness (emQ d l) r w k x)
    (ht : 1 ≤ Nat.dist t l) (i : Fin 3) :
    esArch (eoX d t l r i) ≤ (2:ℝ)^(16*Nat.dist t l+w) := by
  rw [eoX_arch,pow_add]
  exact_mod_cast Nat.mul_le_mul (eoScale_bound hd ht i) (hw.bound i)

lemma eoRow (hd : emTrip d) (hw : emWitness (emQ d l) r w k x)
    (ht : 1 ≤ Nat.dist t l) (ht' : Nat.dist t l ≤ K*w) :
    enRow (16*K+1) w k (eoQ d t) (eoX d t l r) (eoZ d t l) (eoA d t l r) := by
  refine ⟨⟨?_,?_⟩,eoScale_bill hd t l,fun _ => dvd_mul_right _ _,eoA_eq hd _ _ _,
    eoMain hd hw t,eoError hd hw t⟩
  · intro i
    exact (eoX_small hd hw ht i).trans (pow_le_pow_right₀ (by norm_num) (by nlinarith))
  intro i
  rw [eoX,egBill_mul,eoScale_bill hd,one_mul,one_mul]
  apply (egBill_le emPlaces _).trans
  rw [esArch_natAbs,Int.natAbs_natCast]
  exact_mod_cast hw.bound i

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r P Z : Fin 3 → ℕ} {c : Fin 3 → ℤ}

variable {v₀ : emP} {i₀ j₀ : Fin 3}

lemma eoPrime (hd : emTrip d) (hne : i₀ ≠ j₀) :
    ∃ p ∈ emP, (p ∣ emRad d i₀ ∧ ¬ p ∣ emRad d j₀) ∨
      (p ∣ emRad d j₀ ∧ ¬ p ∣ emRad d i₀) := by
  revert i₀ j₀
  rcases hd with rfl|rfl <;> decide

lemma eoPlace_lower (v : emP) {z : ℤ} (hz : z ≠ 0) :
    1 ≤ esArch z * emPlace (some v) z := by
  have hp := emP_prime _ v.property
  have hh : v.val^z.natAbs.factorization v.val ∣ z.natAbs :=
    (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)).mpr le_rfl
  change 1 ≤ esArch z * esPadic v.val hp z
  rw [esArch_natAbs,esPadic_formula hp hz,←div_eq_mul_inv]
  have hpos := hp.pos
  exact (one_le_div (by positivity)).mpr (by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hh)

lemma eoPlace_unit (hv : ¬ v₀.val ∣ a) :
    emPlace (some v₀) (a:ℤ) = 1 := by
  have ha : a ≠ 0 := by intro h; rw [h] at hv; exact hv (dvd_zero _)
  have hp := emP_prime _ v₀.property
  change esPadic v₀.val hp (a:ℤ) = 1
  rw [esPadic_formula hp (by exact_mod_cast ha),Int.natAbs_natCast,
    Nat.factorization_eq_zero_of_not_dvd hv,pow_zero,Nat.cast_one,inv_one]

lemma eoPlace_decay (ha : 0 < a) (hv : v₀.val ∣ a) :
    2 * emPlace (some v₀) (a:ℤ) ≤ 1 := by
  have hp := emP_prime _ v₀.property
  have h₀ := hp.factorization_pos_of_dvd ha.ne' hv
  change 2 * esPadic v₀.val hp (a:ℤ) ≤ 1
  rw [esPadic_formula hp (by positivity),Int.natAbs_natCast,←div_eq_mul_inv]
  have hpos := hp.pos
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast hp.two_le.trans (by
    simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ a.factorization v₀.val from h₀))

lemma eoPower_separate (hd : emTrip d)
    (hi : v₀.val ∣ emRad d i₀) (hj : ¬v₀.val ∣ emRad d j₀)
    (hu : 81*(n+1) ≤ Nat.dist t l) :
    (2:ℝ)^n * emPlace (some v₀) (eoPower d t l i₀) ≤
      emPlace (some v₀) (eoPower d t l j₀) := by
  let a := emRad d i₀
  let m := epfQIdx a (max t l)-epfQIdx a (min t l)
  have hm : n ≤ m := by
    rw [←eoDist] at hu
    have hh : 81*(n+1) ≤ a*(m+1) := hu.trans
      (epfQIdx_diff_lower (hd.radix i₀).1 min_le_max)
    have h₀ : a ≤ 81 := (hd.radix i₀).2
    have := hh.trans (Nat.mul_le_mul_right _ h₀)
    omega
  have h₁ := eoPlace_decay (show 0 < a from lt_of_lt_of_le (by decide : 0 < 2)
    (hd.radix i₀).1) hi
  unfold eoPower
  rw [Nat.cast_pow,Nat.cast_pow,AbsoluteValue.map_pow,AbsoluteValue.map_pow,
    eoPlace_unit hj,one_pow]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm)
    (pow_nonneg ((emPlace _).nonneg _) _)).trans
  rw [←mul_pow]
  exact pow_le_one₀ (mul_nonneg (by norm_num) ((emPlace _).nonneg _)) h₁

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r P Z : Fin 3 → ℕ} {c : Fin 3 → ℤ}

variable {v₀ : emP} {i₀ j₀ : Fin 3}

def eoApart (v : emP) (n : ℕ) (u z : ℤ) :=
  (2:ℝ)^n * emPlace (some v) u ≤ emPlace (some v) z ∨
    (2:ℝ)^n * emPlace (some v) z ≤ emPlace (some v) u

lemma eoApart.symm {u z : ℤ} (h : eoApart v₀ n u z) : eoApart v₀ n z u :=
  Or.symm h

lemma eoScale_apart (hd : emTrip d)
    (hi : v₀.val ∣ emRad d i₀) (hj : ¬v₀.val ∣ emRad d j₀)
    (hu : 81*(n+1) ≤ Nat.dist t l) :
    eoApart v₀ n (eoZ d t l i₀) (eoZ d t l j₀) := by
  have hh := eoPower_separate hd hi hj hu
  unfold eoZ eoScale
  split
  next h =>
    let P := eoPower d t l
    let f := emPlace (some v₀)
    have h₀ : emScale P i₀ * P i₀ = emScale P j₀ * P j₀ :=
      (emScale_eq P i₀).trans (emScale_eq P j₀).symm
    have hh' : f (emScale P i₀)*f (P i₀) = f (emScale P j₀)*f (P j₀) := by
      rw [←AbsoluteValue.map_mul,←AbsoluteValue.map_mul,←Nat.cast_mul,←Nat.cast_mul,h₀]
    right
    apply le_of_mul_le_mul_right _ (f.pos (show (P i₀:ℤ) ≠ 0 by
      exact_mod_cast (eoPower_pos hd t l i₀).ne'))
    rw [hh',mul_right_comm]
    exact mul_le_mul_of_nonneg_right hh (f.nonneg _) |>.trans
      (le_of_eq (mul_comm _ _))
  exact Or.inl hh

lemma eoX_transfer (hw : emWitness (emQ d l) r w k x) (t : ℕ) (v : emP)
    (h : (2:ℝ)^(n+w) * emPlace (some v) (eoZ d t l i₀) ≤
      emPlace (some v) (eoZ d t l j₀)) :
    (2:ℝ)^n * emPlace (some v) (eoX d t l r i₀) ≤ emPlace (some v) (eoX d t l r j₀) := by
  let f := emPlace (some v)
  have hh : 1 ≤ (2:ℝ)^w*f (r j₀) := by
    apply (eoPlace_lower v (show (r j₀:ℤ) ≠ 0 by exact_mod_cast (hw.pos j₀).ne')).trans
    rw [esArch_natAbs,Int.natAbs_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw.bound j₀) (f.nonneg _)
  have he : f (eoX d t l r i₀) ≤ f (eoZ d t l i₀) := by
    rw [eoX,AbsoluteValue.map_mul]
    exact mul_le_of_le_one_right (f.nonneg _) (emPlaces.finite v _)
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^n by positivity)).trans
  apply (le_mul_of_one_le_right (mul_nonneg (by positivity) (f.nonneg _)) hh).trans
  rw [eoX,AbsoluteValue.map_mul]
  convert mul_le_mul_of_nonneg_right h (f.nonneg (r j₀)) using 1
  unfold f eoZ
  rw [pow_add]
  ring
  rfl

lemma eoX_apart (hd : emTrip d) (hw : emWitness (emQ d l) r w k x)
    (hu : 81*(n+w+1) ≤ Nat.dist t l) (hne : i₀ ≠ j₀) :
    ∃ v : emP, eoApart v n (eoX d t l r i₀) (eoX d t l r j₀) := by
  obtain ⟨p,hp,h⟩ := eoPrime hd hne
  let v : emP := ⟨p,hp⟩
  have hh : eoApart v (n+w) (eoZ d t l i₀) (eoZ d t l j₀) := by
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact eoScale_apart hd h₁ h₂ hu
    exact (eoScale_apart hd h₁ h₂ hu).symm
  exact ⟨v,hh.imp (eoX_transfer hw t v) (eoX_transfer hw t v)⟩

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r P Z : Fin 3 → ℕ} {c : Fin 3 → ℤ}

variable {v₀ : emP} {i₀ j₀ : Fin 3}

variable {x₀ y₀ : Fin m → ℤ} {j₁ : Fin m} {I J₀ : enWord m}

lemma eoRatio_simple (v : emP) {x y : ℤ} (h : x = y ∨ y ≠ 0 ∧ esArch y ≤ (2:ℝ)^n) :
    emPlace (some v) x ≤ (2:ℝ)^n * emPlace (some v) y := by
  rcases h with rfl|⟨hy,hy'⟩
  · exact le_mul_of_one_le_left ((emPlace _).nonneg _) (one_le_pow₀ (by norm_num))
  exact (emPlaces.finite v _).trans ((eoPlace_lower v hy).trans
    (mul_le_mul_of_nonneg_right hy' ((emPlace _).nonneg _)))

lemma eoApart_product_dir (v : emP)
    (hj : (2:ℝ)^(n+m*h)*emPlace (some v) (x₀ j₁) ≤ emPlace (some v) (y₀ j₁))
    (hi : ∀ i, i ≠ j₁ → x₀ i = y₀ i ∨ y₀ i ≠ 0 ∧ esArch (y₀ i) ≤ (2:ℝ)^h) :
    (2:ℝ)^n * emPlace (some v) (∏ i,x₀ i) ≤ emPlace (some v) (∏ i,y₀ i) := by
  let f := emPlace (some v)
  let S := (univ : Finset (Fin m)).erase j₁
  have hh : ∏ i ∈ S, f (x₀ i) ≤ (2:ℝ)^(m*h)*∏ i ∈ S,f (y₀ i) := by
    apply (prod_le_prod₀ (s:=S) (fun _ _ => f.nonneg _) (fun i hI =>
      eoRatio_simple v (hi i (mem_erase.mp hI).1))).trans
    rw [prod_mul_distrib,prod_const,←pow_mul,mul_comm h]
    have hc : S.card ≤ m := (card_le_univ _).trans (Fintype.card_fin m).le
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hc))
      (prod_nonneg fun _ _ => f.nonneg _)
  rw [AbsoluteValue.map_prod,AbsoluteValue.map_prod,
    ←mul_prod_erase _ _ (mem_univ j₁),←mul_prod_erase _ (fun i => emPlace (some v) (y₀ i))
      (mem_univ j₁)]
  change (2:ℝ)^n * (f (x₀ j₁)*∏ i ∈ S,f (x₀ i)) ≤
    f (y₀ j₁)*∏ i ∈ S,f (y₀ i)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (f.nonneg _))
    (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hj
    (prod_nonneg fun _ _ => f.nonneg _))
  rw [pow_add]
  unfold f
  exact le_of_eq (by ring)

lemma eoApart_product (v : emP) (hj : eoApart v (n+m*h) (x₀ j₁) (y₀ j₁))
    (hi : ∀ i, i ≠ j₁ → x₀ i = y₀ i ∨
      (x₀ i ≠ 0 ∧ esArch (x₀ i) ≤ (2:ℝ)^h) ∧ (y₀ i ≠ 0 ∧ esArch (y₀ i) ≤ (2:ℝ)^h)) :
    eoApart v n (∏ i,x₀ i) (∏ i,y₀ i) := by
  rcases hj with hj|hj
  · exact Or.inl (eoApart_product_dir v hj (fun i h => (hi i h).imp id And.right))
  exact Or.inr (eoApart_product_dir v hj (fun i h => (hi i h).imp Eq.symm And.left))

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r P Z : Fin 3 → ℕ} {c : Fin 3 → ℤ}

variable {v₀ : emP} {i₀ j₀ : Fin 3}

variable {x₀ y₀ : Fin m → ℤ} {j₁ : Fin m} {I J₀ : enWord m}

variable {f : Fin m → ℕ} {Y : Fin m → Fin 3 → ℕ} {a₀ : Fin m → ℝ}

def eoStep (m : ℕ) := 81*(3^m*m+4+m*17)

lemma eoStep_pos (m : ℕ) : 1 ≤ eoStep m := by unfold eoStep; omega

lemma eoStep_bound (hw : 1 ≤ w) (hL : w ≤ L) (m : ℕ) :
    81*((Fintype.card (enWord m)*m+2)*w+m*(17*L)+w+1) ≤ eoStep m*L := by
  rw [enWord_card,eoStep,mul_assoc]
  apply Nat.mul_le_mul_left
  linarith only [hw,hL,Nat.mul_le_mul_left (3^m*m) hL]

def eoSpaced (M w t : ℕ) (f : Fin m → ℕ) : Prop :=
  (∀ i, M*w ≤ Nat.dist t (f i)) ∧ ∀ i j, i < j → M*Nat.dist t (f i) ≤ Nat.dist t (f j)

lemma eoLast_diff (hne : I ≠ J₀) :
    ∃ j : Fin m, I j ≠ J₀ j ∧ ∀ i, i ≠ j → I i ≠ J₀ i → i < j := by
  let S := univ.filter (fun i => I i ≠ J₀ i)
  have hn : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨S.max' hn,(mem_filter.mp (S.max'_mem hn)).2,
    fun i hi hi' => lt_of_le_of_ne (S.le_max' _ (mem_filter.mpr ⟨mem_univ _,hi'⟩)) hi⟩

lemma eoApart_tensor (hd : emTrip d) (hw : 1 ≤ w)
    (hs : eoSpaced (eoStep m) w t f)
    (he : ∀ i, emWitness (emQ d (f i)) (Y i) w k (a₀ i)) (hne : I ≠ J₀) :
    ∃ v : emP, eoApart v ((Fintype.card (enWord m)*m+2)*w)
      (enTensor (fun i => eoX d t (f i) (Y i)) I)
      (enTensor (fun i => eoX d t (f i) (Y i)) J₀) := by
  obtain ⟨j,hj,hj'⟩ := eoLast_diff hne
  let L := Nat.dist t (f j) / eoStep m
  have hL : w ≤ L := (Nat.le_div_iff_mul_le (eoStep_pos _)).mpr
    ((mul_comm w _).le.trans (hs.1 j))
  have hl : eoStep m*L ≤ Nat.dist t (f j) := Nat.mul_div_le _ _
  have hx := (eoStep_bound hw hL m).trans hl
  obtain ⟨v,hv⟩ := eoX_apart hd (he j) hx hj
  refine ⟨v,eoApart_product (j₁:=j) (h:=17*L) v hv ?_⟩
  intro i hi
  by_cases h : I i = J₀ i
  · exact Or.inl (congrArg (eoX d t (f i) (Y i)) h)
  have hi' := hj' i hi h
  have h₀ : 1 ≤ Nat.dist t (f i) := (Nat.mul_pos (eoStep_pos _) hw).trans_le (hs.1 i)
  have h₁ : Nat.dist t (f i) ≤ L := (Nat.le_div_iff_mul_le (eoStep_pos _)).mpr
    ((mul_comm _ _).le.trans (hs.2 i j hi'))
  have h₂ (b : Fin 3) : eoX d t (f i) (Y i) b ≠ 0 ∧
      esArch (eoX d t (f i) (Y i) b) ≤ (2:ℝ)^(17*L) :=
    ⟨eoX_nonzero hd (he i) t b,
      (eoX_small hd (he i) h₀ b).trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  exact Or.inr ⟨h₂ _,h₂ _⟩

lemma eoFar (hd : emTrip d) (hw : 1 ≤ w)
    (hs : eoSpaced (eoStep m) w t f)
    (he : ∀ i, emWitness (emQ d (f i)) (Y i) w k (a₀ i)) :
    egFar emPlace (Fintype.card (enWord m)) m w
      (enTensor (fun i => eoX d t (f i) (Y i))) := by
  constructor
  · intro I
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => eoX_nonzero hd (he i) t _)
  intro I J h
  obtain ⟨v,hv⟩ := eoApart_tensor hd hw hs he h
  exact ⟨some v,hv.symm⟩

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r P Z : Fin 3 → ℕ} {c : Fin 3 → ℤ}

variable {M : ℕ} {S T : Finset ℕ} {f : Fin m → ℕ}

lemma eoSame_bin (ha : a ≤ t) (hu : a ≤ u) (hh : 0 < H)
    (he : M*(t-a)/H = M*(u-a)/H) : M*(u-t) ≤ H := by
  by_cases h : t ≤ u
  · have hh' : M*(u-a) < M*(t-a)+H := by
      by_contra! h'
      have h₀ := Nat.div_le_div_right (c:=H) h'
      rw [Nat.add_div_right _ hh] at h₀
      omega
    rw [show u-a=t-a+(u-t) by omega,mul_add] at hh'
    omega
  rw [Nat.sub_eq_zero_of_le (by omega),mul_zero]
  exact Nat.zero_le _

lemma eoCluster (hh : 0 < H) (ha : ∀ t ∈ S, a ≤ t ∧ t-a ≤ H)
    (hs : L*(M+1) < S.card) :
    ∃ T : Finset ℕ, T ⊆ S ∧ L < T.card ∧ ∀ t ∈ T, ∀ u ∈ T, M*Nat.dist t u ≤ H := by
  let f (t : ℕ) := M*(t-a)/H
  have hf (t) (ht : t ∈ S) : f t ∈ range (M+1) := by
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hh).mpr
    rw [Nat.succ_mul]
    exact (Nat.mul_le_mul_left M (ha t ht).2).trans_lt (Nat.lt_add_of_pos_right hh)
  have he : ∃ i ∈ range (M+1), L < (S.filter (fun t => f t = i)).card := by
    by_contra! h
    have hu := Finset.card_le_mul_card_image_of_maps_to hf L h
    rw [card_range] at hu
    omega
  obtain ⟨i,_,hi⟩ := he
  refine ⟨_,filter_subset _ _,hi,?_⟩
  intro t ht u hu
  obtain ⟨ht,ht'⟩ := mem_filter.mp ht
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  rcases Nat.le_total t u with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    exact eoSame_bin (ha t ht).1 (ha u hu).1 hh (ht'.trans hu'.symm)
  rw [Nat.dist_eq_sub_of_le_right h]
  exact eoSame_bin (ha u hu).1 (ha t ht).1 hh (hu'.trans ht'.symm)

lemma eoSpaced.snoc (hs : eoSpaced M w t f) (hw : M*w ≤ Nat.dist t u)
    (hu : ∀ i, M*Nat.dist t (f i) ≤ Nat.dist t u) :
    eoSpaced M w t (Fin.snoc (α:=fun _ => ℕ) f u) := by
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last => rwa [Fin.snoc_last]
    | cast i => rw [Fin.snoc_castSucc]; exact hs.1 i
  intro i j hij
  cases i using Fin.lastCases with
  | last => exact False.elim (hij.not_ge (Fin.le_last _))
  | cast i =>
    rw [Fin.snoc_castSucc]
    cases j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hu i
    | cast j =>
      rw [Fin.snoc_castSucc]
      exact hs.2 i j (Fin.castSucc_lt_castSucc_iff.mp hij)

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r P Z : Fin 3 → ℕ} {c : Fin 3 → ℤ}

variable {M : ℕ} {S T : Finset ℕ} {f : Fin m → ℕ}

def eoLimit (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 4*M + eoLimit M m*(2*M+1)

lemma eoEndpoint (ha : a ∈ S) (hb : b ∈ S) (t : ℕ) :
    ∃ u ∈ S, b-a ≤ 2*Nat.dist t u := by
  by_cases h : b-a ≤ 2*Nat.dist t a
  · exact ⟨a,ha,h⟩
  exact ⟨b,hb,by unfold Nat.dist at *; omega⟩

lemma eoChoose (hw : 1 ≤ w) (hM : 1 ≤ M) (hp : epvSeparated w S)
    (hs : eoLimit M m < S.card) :
    ∃ t ∈ S, ∃ f : Fin m → ℕ, (∀ i, f i ∈ S) ∧ eoSpaced M w t f := by
  induction m generalizing S with
  | zero =>
    obtain ⟨t,ht⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hs)
    exact ⟨t,ht,fun _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m ih =>
    rw [eoLimit] at hs
    have hn : S.Nonempty := card_pos.mp (by omega)
    let a := S.min' hn
    let b := S.max' hn
    have ha : a ∈ S := S.min'_mem _
    have hb : b ∈ S := S.max'_mem _
    have h₀ (s) (hs : s ∈ S) : a ≤ s ∧ s ≤ b := ⟨S.min'_le _ hs,S.le_max' _ hs⟩
    have hl : 2*M*w ≤ b-a := by
      by_contra! h
      have hh : S.card ≤ 4*M := by
        apply evSeparated_count hw hp
        intro x hx y hy
        have := h₀ x hx
        have := h₀ y hy
        rw [show 4*M*w = 2*(2*M*w) by ring]
        omega
      omega
    obtain ⟨T,ht,hc,hT⟩ := eoCluster (a:=a) (S:=S) (L:=eoLimit M m) (M:=2*M)
      (show 0 < b-a from lt_of_lt_of_le (by positivity) hl)
      (fun t ht => ⟨(h₀ t ht).1,Nat.sub_le_sub_right (h₀ t ht).2 a⟩) (by omega)
    obtain ⟨t,ht',f,hf,hf'⟩ := ih (hp.subset ht) hc
    obtain ⟨u,hu,hu'⟩ := eoEndpoint ha hb t
    have hw' : M*w ≤ Nat.dist t u := by linarith only [hl,hu']
    have hv (i) : M*Nat.dist t (f i) ≤ Nat.dist t u := by
      linarith only [hT t ht' (f i) (hf i),hu']
    refine ⟨t,ht ht',_,?_,hf'.snoc hw' hv⟩
    intro i
    cases i using Fin.lastCases with
    | last => rwa [Fin.snoc_last]
    | cast i => rw [Fin.snoc_castSucc]; exact ht (hf i)

lemma eoDist_bound (hd : epvWindow H S) (ha : a ∈ S) (hb : b ∈ S) :
    Nat.dist a b ≤ H := by
  have := hd a ha b hb
  have := hd b hb a ha
  unfold Nat.dist
  omega

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r P Z : Fin 3 → ℕ} {c : Fin 3 → ℤ}

variable {M : ℕ} {S T : Finset ℕ} {f : Fin m → ℕ}

lemma eoDist_add (t l w : ℕ) : Nat.dist (t+w) (l+w) = Nat.dist t l := by
  unfold Nat.dist
  omega

lemma eoSpaced.shift (hs : eoSpaced M w t f) (a : ℕ) :
    eoSpaced M w (t+a) (fun i => f i+a) := by
  simpa only [eoSpaced,eoDist_add] using hs

lemma eoFew_aux (hd : emTrip d) (hi : enIncompatible D m) (K : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ k : ℕ, (D+1)*w ≤ D*(2*k) →
    ∀ t : ℕ, ∀ f : Fin m → ℕ, eoSpaced (eoStep m) w t f →
      (∀ i, Nat.dist t (f i) ≤ K*w) →
      (∀ i, ∃ (r : Fin 3 → ℕ) (x : ℝ), emWitness (emQ d (f i)) r w k x) → False := by
  filter_upwards [hi (16*K+1),eventually_ge_atTop 1] with w h₁ hw k hk t f hs hf he
  choose Y A hY using he
  have hh (i : Fin m) : 1 ≤ Nat.dist t (f i) :=
    (Nat.mul_pos (eoStep_pos _) hw).trans_le (hs.1 i)
  exact h₁ k hk (eoQ d t) (fun i => eoX d t (f i) (Y i)) (fun i => eoZ d t (f i))
    (fun i => eoA d t (f i) (Y i)) (fun i => eoRow hd (hY i) (hh i) (hf i))
    (eoFar hd hw hs hY)

theorem eoFew (hd : emTrip d) (hD : 1 ≤ D) {U : ℕ → ℕ}
    (hu : ∀ᶠ w : ℕ in atTop, w < U w ∧ (D+1)*w ≤ D*(2*(U w-w))) :
    ∃ L : ℕ, ∀ K : ℕ, ∀ᶠ w : ℕ in atTop, evFew (emB d) U L K w := by
  obtain ⟨m,hi⟩ := enIncompatible_exists hD
  refine ⟨eoLimit (eoStep m) m,?_⟩
  intro K
  filter_upwards [eoFew_aux hd hi K,hu,eventually_ge_atTop 1] with w h₁ h₂ hw S hs hp hh
  by_contra! h
  obtain ⟨t,ht,f,hf,hf'⟩ := eoChoose hw (eoStep_pos m) hp h
  apply h₁ (U w-w) h₂.2 (t+w) _ (hf'.shift w)
  · intro i
    rw [eoDist_add]
    exact eoDist_bound hs ht (hf i)
  intro i
  apply emWitness_of hd
  rw [Nat.add_sub_of_le h₂.1.le]
  exact hh _ (hf i)

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r P Z : Fin 3 → ℕ} {c : Fin 3 → ℤ}

def eoNext (D w : ℕ) := w + ((D+1)*w/(2*D)+1)

noncomputable def eoSlope (D : ℕ) : ℝ := (3*D+1)/(2*D)

lemma eoNext_gt (D w : ℕ) : w < eoNext D w := Nat.lt_add_of_pos_right (Nat.succ_pos _)

lemma eoNext_lower (hD : 1 ≤ D) (w : ℕ) :
    (D+1)*w ≤ D*(2*(eoNext D w-w)) := by
  rw [eoNext,Nat.add_sub_cancel_left,←mul_assoc,mul_comm D,mul_comm (2*D)]
  exact ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2*D)).mp (Nat.lt_succ_self _)).le

lemma eoNext_upper (hD : 1 ≤ D) (w : ℕ) :
    (eoNext D w:ℝ) ≤ eoSlope D*w+1 := by
  let k := (D+1)*w/(2*D)
  have he : k*(2*D) ≤ (D+1)*w := Nat.div_mul_le_self _ _
  have hh : (eoNext D w:ℝ)*(2*D) ≤ (3*D+1)*w+2*D := by
    exact_mod_cast (show eoNext D w * (2*D) ≤ (3*D+1)*w+2*D by
      change (w+(k+1))*(2*D) ≤ _
      linarith only [he])
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2*D by positivity)
  rw [add_mul,one_mul,eoSlope,mul_right_comm _ (w:ℝ),div_mul_cancel₀ _ (by positivity)]
  exact hh

lemma eoSlope_lt (hD : 1 ≤ D) : 1 < eoSlope D := by
  unfold eoSlope
  rw [lt_div_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α:=ℝ) D]

lemma eoNext_eventual (hD : 1 ≤ D) (hy : eoSlope D < y) :
    ∀ᶠ w : ℕ in atTop, w < eoNext D w ∧ (eoNext D w:ℝ) ≤ y*w := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(y-eoSlope D))
  filter_upwards [eventually_ge_atTop N] with w hw
  have hh : 1/(y-eoSlope D) < w := hN.trans_le (Nat.cast_le.mpr hw)
  exact ⟨eoNext_gt _ _,(eoNext_upper hD _).trans (by
    linarith only [(div_lt_iff₀ (sub_pos.mpr hy)).mp hh])⟩

lemma eoSlope_choose (hx : 0 < x)
    (hx' : x < (if d = 6 then 3/5 else 2/3)) :
    ∃ D : ℕ, 1 ≤ D ∧ (d = 6 → D = 3) ∧ x*eoSlope D < 1 := by
  by_cases hd : d = 6
  · rw [ite_eq_left hd] at hx'
    exact ⟨3,by decide,fun _ => rfl,by norm_num [eoSlope]; linarith⟩
  rw [ite_eq_right hd] at hx'
  obtain ⟨D,hD⟩ := exists_nat_gt (x/(2-3*x))
  have hp : 0 < 2-3*x := by linarith
  have hD' : 0 < (D:ℝ) := (div_pos hx hp).trans hD
  have h₀ : 0 < D := by exact_mod_cast hD'
  refine ⟨D,h₀,fun he => False.elim (hd he),?_⟩
  rw [eoSlope,←mul_div_assoc,div_lt_one (by positivity)]
  linarith only [(div_lt_iff₀ hp).mp hD]

end
end

section

section
open Finset Filter Matrix
open scoped Classical
variable {a b d W H R C D E K L J h p q n m t u v w i j k l : ℕ} {B : Finset ℕ}
  {x y : ℝ} {Q r P Z : Fin 3 → ℕ} {c : Fin 3 → ℤ}

lemma eoRoutine (hd : emTrip d) (hD : 1 ≤ D)
    (hD' : d = 6 → D = 3) (hy : eoSlope D < y) :
    ∃ L : ℕ, evRoutine (emB d) (eoNext D) y L := by
  obtain ⟨L,hL⟩ := eoFew hd hD (U:=eoNext D)
    (Eventually.of_forall fun _ => ⟨eoNext_gt _ _,eoNext_lower hD _⟩)
  refine ⟨L,(eoSlope_lt hD).trans hy,eoNext_eventual hD hy,?_,hL⟩
  filter_upwards [emLarge_at hd hD] with w hw a ha
  have hh : d = 6 → 2*w ≤ 3*(eoNext D w-w) := by
    intro he
    have := eoNext_lower hD w
    rw [hD' he] at this ⊢
    omega
  have he := hw (eoNext D w-w) a (eoNext_lower hD w) hh ha
  rwa [Nat.add_sub_of_le (eoNext_gt D w).le] at he

lemma eoWide (hd : emTrip d) : ∃ C : ℕ, evWide (emB d) C := by
  have hc : Nat.Coprime 81 4 := by decide
  apply evWide_of (a:=81) (b:=4) (fun _ hb => (hd.base hb).1)
    (by simp [emB]) (by simp [emB]) hc
  intro i j hi _ he
  have hh := hc.pow i j
  rw [←he,Nat.coprime_self] at hh
  exact (one_lt_pow₀ (by decide : 1 < 81) hi.ne').ne hh.symm

theorem epv_schedules {R : ℝ} (hd : d = 6 ∨ d = 7) (hR : 0 < R)
    (hR' : R < (if d = 6 then 3/5 else 2/3)) :
    epvSchedules {81,4,d} R := by
  have hh : emTrip d := hd
  obtain ⟨D,hD,hD',he⟩ := eoSlope_choose hR hR'
  have hu : eoSlope D < 1/R := (lt_div_iff₀ hR).mpr (by rwa [mul_comm])
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between hu
  obtain ⟨L,hr⟩ := eoRoutine hh hD hD' hρ
  obtain ⟨C,hC⟩ := eoWide hh
  have h3 : (emB d).card = 3 := by rcases hd with rfl|rfl <;> decide
  exact evSchedules hr hC h3 (fun _ hb => (hh.base hb).1) hR
    (by rw [mul_comm]; exact (lt_div_iff₀ hR).mp hρ')

end
end

section EPNBase
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b n j W : ℕ} {D : ℝ} {full : Bool}

noncomputable def epnLog (A : ℕ → ℝ) (n : ℕ) := Real.log (epfMax A n)
noncomputable def epnMass (A : ℕ → ℝ) (a b : ℕ) := epnLog A b - epnLog A a

lemma epn_mono (ha : epfMeans A) : Monotone (epnLog A) :=
  fun i _ h => Real.log_le_log (epf_max_pos ha i) (epf_max_mono _ h)

lemma epn_positive (ha : epfMeans A) (h : a ≤ b) : 0 ≤ epnMass A a b :=
  sub_nonneg.mpr (epn_mono ha h)

lemma epn_enlarge (ha : epfMeans A) {x y : ℕ} (h : x ≤ a) (h' : b ≤ y) :
    epnMass A a b ≤ epnMass A x y :=
  sub_le_sub (epn_mono ha h') (epn_mono ha h)

lemma epn_split (A : ℕ → ℝ) (a b c : ℕ) :
    epnMass A a c = epnMass A a b + epnMass A b c := by unfold epnMass; ring

lemma epn_cells (A : ℕ → ℝ) (a s m : ℕ) :
    ∑ i ∈ range m, epnMass A (a+i*s) (a+(i+1)*s) = epnMass A a (a+m*s) := by
  simpa [epnMass] using sum_range_sub (fun i => epnLog A (a+i*s)) m

lemma epn_step (ha : epfMeans A) (a : ℕ) : epnMass A a (a+1) ≤ 65 := by
  have hp := epf_max_pos ha a
  have hh : epfMax A (a+1) ≤ 2^65 * epfMax A a := by
    refine sup'_le _ _ (fun n hn => ?_)
    rw [mem_range] at hn
    rcases (show n ≤ a+1 by omega).eq_or_lt with rfl|h
    · exact (ha.step a).trans (mul_le_mul_of_nonneg_left (epf_max_ge A le_rfl) (by positivity))
    exact (epf_max_ge A (by omega : n ≤ a)).trans
      (le_mul_of_one_le_left hp.le (by norm_num))
  have he := Real.log_le_log (epf_max_pos ha _) hh
  rw [Real.log_mul (by positivity) hp.ne',Real.log_pow] at he
  unfold epnMass epnLog
  norm_num at he
  linarith [Real.log_two_lt_d9]

lemma epn_linear (ha : epfMeans A) (a b : ℕ) :
    epnMass A a b ≤ 65*((b-a:ℕ):ℝ) := by
  rcases le_total b a with h|h
  · exact (sub_nonpos.mpr (epn_mono ha h)).trans (by positivity)
  have he := epn_cells A a 1 (b-a)
  rw [mul_one,Nat.add_sub_of_le h] at he
  rw [← he]
  refine (sum_le_sum (g:=fun _ => (65:ℝ)) fun i _ => ?_).trans (by
    simp [mul_comm])
  simpa [add_assoc] using epn_step ha (a+i)

lemma epn_slow (ha : epfMeans A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, epnMass A 0 n < ε*n := by
  obtain ⟨C,hC,h⟩ := ha.growth _ (Real.one_lt_exp_iff.mpr (by positivity : 0 < ε/2))
  have hp := zero_lt_one.trans_le hC
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((Real.log C-epnLog A 0)/(ε/2)))] with n hn
  change _ < (n:ℝ) at hn
  rw [div_lt_iff₀ (by positivity)] at hn
  have hh : epfMax A n ≤ C * Real.exp (ε/2)^n :=
    sup'_le _ _ (fun j hj => (h j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (by positivity))
        (by rw [mem_range] at hj; omega)) hp.le))
  have hh' := Real.log_le_log (epf_max_pos ha _) hh
  rw [Real.log_mul hp.ne' (by positivity),Real.log_pow,Real.log_exp] at hh'
  unfold epnMass
  change _ - epnLog A 0 < _
  linarith [show epnLog A n ≤ _ from hh']

lemma epn_gain (ha : epfMeans A) (hab : a ≤ b) (hD : 1 ≤ D)
    (ht : full = true → a = 0)
    (hm : full = false → 1/D ≤ epnMass A a b) :
    ∃ j : ℕ, a ≤ j ∧ j ≤ b ∧ 0 < epfGain A full a j ∧
      ∀ v : ℕ, Real.log (epfMax A v / epfGain A full a j) ≤
        epnMass A b v + Real.log (2*D) := by
  obtain ⟨j,hj,hj'⟩ := exists_mem_eq_sup' (s:=range (b+1)) (nonempty_range_iff.mpr (by omega)) A
  have hb : epfMax A b = A j := hj'
  have hj₀ := mem_range.mp hj
  have hD' := zero_lt_one.trans_le hD
  have H : a ≤ j ∧ epfMax A b ≤ 2*D*epfGain A full a j := by
    cases full
    · have hpos := epf_max_pos ha a
      have hh := hm rfl
      rw [epnMass,epnLog,epnLog,← Real.log_div (epf_max_pos ha b).ne' hpos.ne'] at hh
      have h := hh.trans (Real.log_le_sub_one_of_pos (div_pos (epf_max_pos ha b) hpos))
      rw [le_sub_iff_add_le,le_div_iff₀ hpos,add_mul,one_mul,one_div_mul_eq_div,
        ← le_sub_iff_add_le,div_le_iff₀ hD'] at h
      have hp : epfMax A a < epfMax A b := by nlinarith
      constructor
      · by_contra! h
        linarith [epf_max_ge A h.le]
      · simp only [epfGain,Bool.false_eq_true,ite_false]
        have hv : epfMax A b-epfMax A a ≤ (epfMax A b-epfMax A a)*D :=
          le_mul_of_one_le_right (by linarith) hD
        nlinarith only [h,hv,mul_le_mul_of_nonneg_left (epf_max_ge A (le_refl a)) hD'.le,
          congrArg (fun z => D*z) hb]
    · refine ⟨by rw [ht rfl]; omega,?_⟩
      simp only [epfGain,ite_true,sub_zero,hb]
      exact le_mul_of_one_le_left (ha.pos _).le (by linarith)
  have hg : 0 < epfGain A full a j :=
    pos_of_mul_pos_right ((epf_max_pos ha b).trans_le H.2) (by positivity)
  refine ⟨j,H.1,by omega,hg,fun v => ?_⟩
  have h := Real.log_le_log (epf_max_pos ha b) H.2
  rw [Real.log_mul (by positivity) hg.ne'] at h
  rw [Real.log_div (epf_max_pos ha v).ne' hg.ne',epnMass,epnLog,epnLog]
  linarith

end EPNBase

section EPNRecord
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a b d m n u v W K t s R : ℕ} {x y : ℝ}

lemma epn_approx (d u : ℕ) (x : ℝ) :
    |(epfQ d u:ℝ)*|x| - evFinal d u x| ≤ 1/2 := by
  have hh := abs_abs_sub_abs_le_abs_sub ((epfQ d u:ℝ)*x) (epfRound (epfQ d u*x):ℝ)
  rw [abs_mul,Nat.abs_cast,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at hh
  exact hh.trans (epfRound_err _)

lemma epn_shell (hx : evShell t x) (R : ℕ) :
    1 < |(|x| / 2^R)| * 2^(t+R+1) := by
  rw [abs_of_nonneg (by positivity),show t+R+1 = R+(t+1) by omega,pow_add,
    ← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact hx.2.2

lemma epn_phase (he : evFinal d (t+R) x = evFinal d (s+R) y) :
    (2:ℝ)^R * |(epfQ d (t+R):ℝ)*(|x|/2^R) - epfQ d (s+R)*(|y|/2^R)| ≤ 2*(1:ℕ) := by
  have hh := epn_approx d (t+R) x
  rw [he] at hh
  have hn := epn_approx d (s+R) y
  rw [← mul_div_assoc,← mul_div_assoc,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^R),
    mul_div_cancel₀ _ (by positivity)]
  norm_num
  rw [abs_le] at *
  constructor <;> linarith

lemma epn_same (H : epfAxes a b) (hr : epfRecord a b m)
    (hx : evShell t x) (hy : evShell s y) (hu : s < t+2^m) (hw : m+8 ≤ R)
    (h₁ : evFinal a (t+R) x = evFinal a (s+R) y)
    (h₂ : evFinal b (t+R) x = evFinal b (s+R) y) : s-t ≤ a := by
  by_contra! h
  have hh := epf_log_phase_near (m:=R) (E:=1) H (epn_shell hx R) (epn_shell hy R)
    (fun d hd => by
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with hd|hd <;> subst d
      · exact epn_phase h₁
      exact epn_phase h₂)
  rw [abs_sub_comm] at hh
  have hv := hr (t+R) (s+R) (by omega) (by omega)
  have he := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw)
    (abs_nonneg (epfPhaseLog a b (s+R)-epfPhaseLog a b (t+R)))
  rw [pow_add] at he hv
  norm_num at hh
  linarith

lemma epn_record_card (H : epfAxes a b) (ha : a ∈ B) (hb : b ∈ B)
    (hr : epfRecord a b m) (hm : n+3 ≤ m) (h' : m+8 ≤ W) (hw : W ≤ 2^n) (ha' : a ≤ W)
    (S : Finset ℕ) (hs : epvSeparated W S) (hu : epvWindow (2^n) S)
    (hf : ∀ t ∈ S, epvMiss B t W K) :
    S.card ≤ 7 * ((evWords a W K).card * (evWords b W K).card) := by
  choose! t x g hg using fun u hu => evMiss_word H.left H.right ha hb le_rfl (hf u hu)
  rw [← card_product]
  apply Finset.card_le_mul_card_image_of_maps_to (f:=g) (fun u hu => (hg u hu).1)
  intro z _
  apply evSeparated_count (by omega : 1 ≤ W)
  · intro u hu v hv
    exact hs u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
  intro u hu' v hv'
  obtain ⟨hu₀,hu'⟩ := mem_filter.mp hu'
  obtain ⟨hv₀,hv'⟩ := mem_filter.mp hv'
  obtain ⟨_,hu₁,hu₂,hu₃,hu₄,hu₅⟩ := hg u hu₀
  obtain ⟨_,hv₁,hv₂,hv₃,hv₄,hv₅⟩ := hg v hv₀
  rw [hu'] at hu₄ hu₅
  rw [hv'] at hv₄ hv₅
  have htu : t v < t u+2^m := by
    have := hu u hu₀ v hv₀
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    rw [pow_add] at he
    norm_num at he
    omega
  have := epn_same H hr hu₃ hv₃ htu h' (hu₄.symm.trans hv₄) (hu₅.symm.trans hv₅)
  omega

end EPNRecord
