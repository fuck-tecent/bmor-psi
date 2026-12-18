import Mathlib
open Finset
namespace MS18
noncomputable section
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

lemma reprL (g : (Ω → ℝ) →ₗ[ℝ] ℝ) (v : Ω → ℝ) :
    g v = ∑ i, g (Pi.single i 1) * v i := by
  have e : v = ∑ i, v i • (Pi.single i 1 : Ω → ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv => lhs; rw [e, map_sum]
  simp [mul_comm]

def cost (p : Ω) (m v : Ω → ℝ) := ∑ i ∈ univ.erase p, m i * |v i|
def rad (p : Ω) (m : Ω → ℝ) (V : Submodule ℝ (Ω → ℝ)) :=
  sInf {t | ∃ v ∈ V, v p = 1 ∧ t = cost p m v}
def orth (m : Ω → ℝ) (V : Submodule ℝ (Ω → ℝ)) (d : Ω → ℝ) :=
  ∀ v ∈ V, ∑ i, m i * d i * v i = 0

set_option maxHeartbeats 800000 in
lemma radius (p : Ω) (m : Ω → ℝ) (V : Submodule ℝ (Ω → ℝ))
    (mp : m p = 1) (hm : ∀ i, 0 < m i) (hu : (fun _ => (1:ℝ)) ∈ V) :
    (∀ d, orth m V d → (∀ i, i ≠ p → |d i| ≤ 1) → -d p ≤ rad p m V) ∧
    ∃ d, orth m V d ∧ (∀ i, i ≠ p → |d i| ≤ 1) ∧ -d p = rad p m V := by
  let r := rad p m V
  have pos (v : Ω → ℝ) : 0 ≤ cost p m v :=
    sum_nonneg fun i _ => mul_nonneg (hm i).le (abs_nonneg _)
  have ne : {t | ∃ v ∈ V, v p = 1 ∧ t = cost p m v}.Nonempty :=
    ⟨_, _, hu, rfl, rfl⟩
  have rp : 0 ≤ r := le_csInf ne (by rintro _ ⟨v,_,_,rfl⟩; exact pos v)
  constructor
  · intro d hd hb
    apply le_csInf ne
    rintro _ ⟨v,hv,he,rfl⟩
    have h := hd v hv
    rw [← add_sum_erase _ _ (mem_univ p), mp, he, one_mul, mul_one] at h
    rw [show -d p = _ from (neg_eq_iff_add_eq_zero.mpr h.symm.symm)]
    apply sum_le_sum
    intro i hi
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hm i).le
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hb i (mem_erase.mp hi).1))
  let F : (Ω → ℝ) →ₗ.[ℝ] ℝ := ⟨V, r • (LinearMap.proj p).comp V.subtype⟩
  have hom (c : ℝ) (hc : 0 < c) (v : Ω → ℝ) : cost p m (c • v) = c * cost p m v := by
    simp only [cost, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have bound (v : V) : r * v.val p ≤ cost p m v.val := by
    by_cases h : 0 < v.val p
    · have h' : r ≤ cost p m ((v.val p)⁻¹ • v.val) := by
        apply csInf_le
        · exact ⟨0, by rintro _ ⟨w,_,_,rfl⟩; exact pos w⟩
        exact ⟨_, V.smul_mem _ v.property, inv_mul_cancel₀ h.ne', rfl⟩
      rw [hom _ (inv_pos.mpr h), ← div_eq_inv_mul] at h'
      exact (le_div_iff₀ h).mp h'
    exact (mul_nonpos_of_nonneg_of_nonpos rp (le_of_not_gt h)).trans (pos _)
  obtain ⟨g,hg,hb⟩ := exists_extension_of_le_sublinear F (cost p m) hom (by
    intro x y
    unfold cost
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hm i).le) bound
  let a (i : Ω) := g (Pi.single i 1)
  have ap : a p = 0 := by
    have h := hb (Pi.single p 1)
    have k := hb (-Pi.single p 1)
    have z : cost p m (Pi.single p 1) = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [(mem_erase.mp hi).1]
    rw [map_neg, show cost p m (-Pi.single p 1) = cost p m (Pi.single p 1) by simp [cost], z] at k
    rw [z] at h
    exact le_antisymm h (neg_nonpos.mp k)
  let d (i : Ω) := if i = p then -r else a i / m i
  refine ⟨d, ?_, ?_, by simp [d,r]⟩
  · intro v hv
    have e : g v = r * v p := hg ⟨v,hv⟩
    rw [reprL, ← add_sum_erase _ _ (mem_univ p)] at e
    change a p * v p + ∑ i ∈ univ.erase p, a i * v i = _ at e
    rw [ap, zero_mul, zero_add] at e
    rw [← add_sum_erase _ _ (mem_univ p), mp, one_mul, show d p = -r by simp [d], neg_mul, ← e, neg_add_eq_zero]
    apply sum_congr rfl
    intro i hi
    simp [d, (mem_erase.mp hi).1, mul_div_cancel₀ _ (hm i).ne']
  · intro i hi
    have h := hb (Pi.single i 1)
    have k := hb (-Pi.single i 1)
    have z : cost p m (Pi.single i 1) = m i := by
      unfold cost
      rw [sum_eq_single_of_mem i (mem_erase.mpr ⟨hi, mem_univ i⟩)]
      · simp
      · intro j _ hj
        simp [hj]
    rw [z] at h
    rw [map_neg, show cost p m (-Pi.single i 1) = cost p m (Pi.single i 1) by simp [cost], z] at k
    simp only [d, ite_eq_right hi, abs_div, abs_of_pos (hm i)]
    exact (div_le_one (hm i)).mpr (abs_le.mpr ⟨neg_le.mp k, h⟩)

omit [DecidableEq Ω] in
set_option maxHeartbeats 600000 in
lemma positiveExt (S : Submodule ℝ (Ω → ℝ)) (hu : (fun _ => (1:ℝ)) ∈ S)
    (J : (Ω → ℝ) →ₗ[ℝ] ℝ) (hj : ∀ x, 0 ≤ x → 0 ≤ J x)
    (h1 : 0 < J (fun _ => 1)) (H : Ω → ℝ) (b : ℝ)
    (hb : ∀ v ∈ S, v ≤ H → J v ≤ b) :
    ∃ g : (Ω → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ S, g v = J v) ∧ (∀ v, 0 ≤ v → 0 ≤ g v) ∧ g H ≤ b := by
  let u : Ω → ℝ := (J (fun _ => 1))⁻¹ • (fun _ => (1:ℝ))
  have su : u ∈ S := S.smul_mem _ hu
  have ju : J u = 1 := by simp [u, h1.ne']
  let K := b • u - H
  let C : PointedCone ℝ (Ω → ℝ) :=
    { carrier := {x | ∃ c : ℝ, 0 ≤ c ∧ c • K ≤ x}
      zero_mem' := ⟨0, le_rfl, by simp⟩, add_mem' := by
        rintro x y ⟨a,ha,hx⟩ ⟨d,hd,hy⟩
        exact ⟨a+d, add_nonneg ha hd, by rw [add_smul]; exact add_le_add hx hy⟩
      smul_mem' := by
        rintro ⟨a,ha⟩ x ⟨c,hc,hx⟩
        exact ⟨a*c, mul_nonneg ha hc, by rw [← smul_smul]; exact smul_le_smul_of_nonneg_left hx ha⟩ }
  let F : (Ω → ℝ) →ₗ.[ℝ] ℝ := ⟨S, J.comp S.subtype⟩
  have pos (x : S) (hx : x.val ∈ C) : 0 ≤ J x.val := by
    obtain ⟨c,hc,h⟩ := hx
    rcases hc.eq_or_lt with he|ht
    · rw [← he, zero_smul] at h
      exact hj _ h
    have le : K ≤ c⁻¹ • x.val := by
      simpa [smul_smul,ht.ne'] using smul_le_smul_of_nonneg_left h (inv_pos.mpr ht).le
    have q := hb _ (S.sub_mem (S.smul_mem b su) (S.smul_mem c⁻¹ x.property))
      (sub_le_comm.mp le)
    rw [map_sub, map_smul, ju, map_smul, smul_eq_mul, mul_one, smul_eq_mul] at q
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ c⁻¹ * J x.val) (inv_pos.mpr ht)
  obtain ⟨g,e,hg⟩ := riesz_extension C F pos (by
    intro y
    refine ⟨⟨_, S.smul_mem (∑ i, |y i|) hu⟩, 0, le_rfl, ?_⟩
    rw [zero_smul]
    intro i
    change 0 ≤ (∑ j, |y j|) * 1 + y i
    rw [mul_one]
    exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (single_le_sum (f := fun j => |y j|) (fun j _ => abs_nonneg _) (mem_univ i))))
  have eg (v) (hv : v ∈ S) : g v = J v := e ⟨v,hv⟩
  refine ⟨g,eg,fun v hv => hg _ ⟨0,le_rfl,by simpa⟩,?_⟩
  have t := hg K ⟨1,zero_le_one,by simp⟩
  simpa [K,eg _ su,ju] using t

def slots (V : Submodule ℝ (Ω → ℝ)) : Submodule ℝ (Ω × Ω → ℝ) :=
  { carrier := {q | ∃ a b : Ω × Ω → ℝ, (∀ y, (fun x => a (x,y)) ∈ V) ∧
      (∀ x, (fun y => b (x,y)) ∈ V) ∧ ∀ x y, q (x,y) = a (x,y) + b (x,y)}
    zero_mem' := ⟨0,0,fun _ => V.zero_mem,fun _ => V.zero_mem,fun _ _ => (zero_add _).symm⟩, add_mem' := by
      rintro _ _ ⟨a,b,ha,hb,e⟩ ⟨c,d,hc,hd,f⟩
      exact ⟨a+c,b+d,fun y => V.add_mem (ha y) (hc y),fun x => V.add_mem (hb x) (hd x),
        fun x y => by simp only [Pi.add_apply,e,f]; ring⟩
    smul_mem' := by
      rintro r _ ⟨a,b,ha,hb,e⟩
      exact ⟨r • a,r • b,fun y => V.smul_mem r (ha y),fun x => V.smul_mem r (hb x),
        fun x y => by simp only [Pi.smul_apply,e,smul_add]⟩ }

def pair (Z q : Ω × Ω → ℝ) := ∑ x, ∑ y, Z (x,y) * q (x,y)
def prod (m : Ω → ℝ) (t : Ω × Ω) := m t.1 * m t.2
def valB (p : Ω) (m : Ω → ℝ) (V : Submodule ℝ (Ω → ℝ)) :=
  letI := Classical.propDecidable
  sSup {t | ∃ q ∈ slots V, (∀ x y, q (x,y) ≤ if x = p ∧ y = p then 1 else 0) ∧ t = pair (prod m) q}
def dual (m : Ω → ℝ) (V : Submodule ℝ (Ω → ℝ)) (Z : Ω × Ω → ℝ) :=
  (∀ x y, 0 ≤ Z (x,y)) ∧ ∀ q ∈ slots V, pair Z q = pair (prod m) q

variable (p : Ω) (m : Ω → ℝ) (V : Submodule ℝ (Ω → ℝ))
omit [DecidableEq Ω] in
lemma feasible (Z : Ω × Ω → ℝ) (hz : ∀ x y, 0 ≤ Z (x,y))
    (hs : ∀ x y, Z (x,y) = Z (y,x))
    (hr : ∀ x v, v ∈ V → ∑ y, Z (x,y) * v y = ∑ y, m x * m y * v y) :
    dual m V Z := by
  refine ⟨hz,?_⟩
  rintro q ⟨a,b,ha,hb,e⟩
  simp only [pair,prod,e,mul_add,sum_add_distrib]
  congr 1
  · rw [sum_comm, sum_comm (f := fun x y => m x * m y * a (x,y))]
    apply sum_congr rfl
    intro y _
    simpa only [hs y, mul_comm (m y)] using hr y _ (ha y)
  · exact sum_congr rfl fun x _ => hr x _ (hb x)

lemma weak (Z : Ω × Ω → ℝ) (h : dual m V Z) : valB p m V ≤ Z (p,p) := by
  apply csSup_le
  · exact ⟨_,0,(slots V).zero_mem,fun x y => by simp; split <;> norm_num,rfl⟩
  rintro _ ⟨q,hq,he,rfl⟩
  have he' (x y) : q (x,y) ≤ if x = p ∧ y = p then 1 else 0 := by
    specialize he x y
    split <;> rename_i ht <;> simpa [ht] using he
  rw [← h.2 q hq]
  calc
    _ ≤ ∑ x, ∑ y, Z (x,y) * (if x = p ∧ y = p then 1 else 0) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (he' x y) (h.1 x y)
    _ = _ := by simp [ite_and,mul_ite]

lemma minor (hm : ∀ i, 0 < m i) (q : Ω × Ω → ℝ) (hq : q ∈ slots V)
    (he : ∀ x y, q (x,y) ≤ if x = p ∧ y = p then 1 else 0) :
    pair (prod m) q ≤ valB p m V := by
  unfold valB
  apply le_csSup _ (show pair (prod m) q ∈ {t | ∃ q ∈ slots V, (∀ x y, q (x,y) ≤ @ite ℝ (x = p ∧ y = p) (Classical.propDecidable _) 1 0) ∧ t = pair (prod m) q} from ⟨q,hq,fun x y => by specialize he x y; split <;> rename_i ht <;> simpa [ht] using he,rfl⟩)
  refine ⟨pair (prod m) (fun _ => 1), ?_⟩
  rintro _ ⟨a,_,ha,rfl⟩
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left ((ha x y).trans (by split <;> norm_num)) (mul_pos (hm x) (hm y)).le

set_option maxHeartbeats 600000 in
lemma strong (hm : ∀ i, 0 < m i) (hu : (fun _ => (1:ℝ)) ∈ V) :
    ∃ Z, dual m V Z ∧ (∀ x y, Z (x,y) = Z (y,x)) ∧ Z (p,p) = valB p m V := by
  let J : (Ω × Ω → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := pair (prod m)
      map_add' := by intros; simp [pair,mul_add,sum_add_distrib]
      map_smul' := by intros; simp [pair,mul_sum,mul_left_comm] }
  have oneS : (fun _ => (1:ℝ)) ∈ slots V :=
    ⟨fun _ => 1,0,fun _ => hu,fun _ => V.zero_mem,fun _ _ => (add_zero _).symm⟩
  have hj (q) (h : 0 ≤ q) : 0 ≤ J q :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_pos (hm x) (hm y)).le (h (x,y))
  have : Nonempty Ω := ⟨p⟩
  have j1 : 0 < J (fun _ => 1) :=
    sum_pos (fun x _ => sum_pos (fun y _ => mul_pos (mul_pos (hm x) (hm y)) zero_lt_one) univ_nonempty) univ_nonempty
  obtain ⟨g,e,hg,gb⟩ := positiveExt (slots V) oneS J hj j1 (Pi.single (p,p) 1) (valB p m V)
    (fun q hq h => minor p m V hm q hq fun x y => by simpa [Pi.single_apply] using h (x,y))
  let A (t : Ω × Ω) := g (Pi.single t 1)
  have an (t) : 0 ≤ A t := hg _ (by intro i; simp [Pi.single_apply]; split <;> norm_num)
  have ae (q) (hq : q ∈ slots V) : pair A q = pair (prod m) q := by
    have t := e q hq
    rw [reprL, Fintype.sum_prod_type] at t
    exact t
  let Z (t : Ω × Ω) := (A t + A t.swap) / 2
  have dz : dual m V Z := by
    refine ⟨fun x y => div_nonneg (add_nonneg (an _) (an _)) (by norm_num), ?_⟩
    intro q hq
    have hq' : (fun t => q t.swap) ∈ slots V := by
      obtain ⟨a,b,ha,hb,d⟩ := hq
      exact ⟨fun t => b t.swap,fun t => a t.swap,hb,ha,fun x y => (d y x).trans (add_comm _ _)⟩
    have t := ae _ hq'
    unfold pair prod at t
    rw [sum_comm, sum_comm (f := fun x y => m x * m y * q (x,y).swap)] at t
    have t' : (∑ x, ∑ y, A (y,x) * q (x,y)) = pair (prod m) q := by
      refine t.trans ?_
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [prod,mul_comm]
    simp only [pair,Z,Prod.swap_prod_mk,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
    unfold pair at t'
    have u := ae q hq
    unfold pair at u
    rw [t',u]
    ring
  refine ⟨Z,dz,fun x y => by simp [Z,add_comm], le_antisymm ?_ (weak p m V Z dz)⟩
  change (A (p,p) + A (p,p)) / 2 ≤ _
  change A (p,p) ≤ _ at gb
  linarith

lemma upper (mp : m p = 1) (hm : ∀ i, 0 < m i) (hu : (fun _ => (1:ℝ)) ∈ V) :
    valB p m V ≤ max 0 (1 - rad p m V ^ 2) := by
  obtain ⟨d,hd,hb,hr⟩ := (radius p m V mp hm hu).2
  let c := max 1 |d p|
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let a i := d i / c
  have ha (i) : |a i| ≤ 1 := by
    unfold a
    rw [abs_div, abs_of_pos hc, div_le_one hc]
    by_cases h : i = p
    · subst i; exact le_max_right _ _
    exact (hb i h).trans (le_max_left _ _)
  let Z (t : Ω × Ω) := m t.1 * m t.2 * (1 - a t.1 * a t.2)
  have hz : dual m V Z := by
    apply feasible
    · intro x y
      apply mul_nonneg (mul_pos (hm x) (hm y)).le
      apply sub_nonneg.mpr
      exact (le_abs_self _).trans (by rw [abs_mul]; exact ((mul_le_of_le_one_left (abs_nonneg _) (ha x)).trans (ha y)))
    · intro x y
      simp [Z,mul_comm]
    · intro x v hv
      calc
        _ = ∑ y, (m x * m y * v y - (m x * a x / c) * (m y * d y * v y)) :=
          sum_congr rfl fun y _ => by simp only [Z,a]; ring
        _ = _ := by rw [sum_sub_distrib, ← mul_sum, hd v hv, mul_zero, sub_zero]
  apply (weak p m V Z hz).trans
  simp only [Z,mp,one_mul,a,← hr]
  rcases le_total |d p| 1 with h|h
  · rw [show c = 1 from max_eq_left h, div_one, neg_sq, sq]
    exact le_max_right _ _
  · rw [show c = |d p| from max_eq_right h, ← sq, div_pow, sq_abs, div_self (pow_ne_zero 2 (abs_pos.mp (lt_of_lt_of_le zero_lt_one h))), sub_self]
    exact le_max_left _ _

set_option maxHeartbeats 500000 in
lemma lower (mp : m p = 1) (hm : ∀ i, 0 < m i) (hu : (fun _ => (1:ℝ)) ∈ V)
    (f : Ω → ℝ) (hf : f ∈ V)
    (P : Ω → ℝ) (hp : ∀ i, P i = if i = p then 1 else 0) :
    let g := fun i => f i - P i
    1 - ((∑ i, m i * g i)^2 + (∑ i, m i) * ∑ i, m i * (g i)^2) ≤ valB p m V := by
  intro g
  let q (t : Ω × Ω) := P t.1 * P t.2 - g t.1 * g t.2 - (g t.1 ^ 2 + g t.2 ^ 2) / 2
  have hq : q ∈ slots V := by
    refine ⟨fun t => P t.2 * f t.1 - g t.2 ^ 2 / 2 * 1,
      fun t => (-g t.1) * f t.2 - g t.1 ^ 2 / 2 * 1,
      fun y => V.sub_mem (V.smul_mem (P y) hf) (V.smul_mem (g y ^ 2 / 2) hu),
      fun x => V.sub_mem (V.smul_mem (-g x) hf) (V.smul_mem (g x ^ 2 / 2) hu),?_⟩
    intro x y
    simp only [q,g]
    ring
  have le (x y) : q (x,y) ≤ if x = p ∧ y = p then 1 else 0 := by
    have eq : P x * P y = if x = p ∧ y = p then 1 else 0 := by
      rw [hp,hp]; split_ifs <;> norm_num <;> grind
    rw [← eq]
    simp only [q]
    nlinarith [sq_nonneg (g x + g y)]
  apply le_trans _ (minor p m V hm q hq le)
  apply le_of_eq
  have h : (∑ i, m i * P i) = 1 := by simp [hp,mul_ite,mp]
  calc
    _ = (∑ i, m i * P i)^2 - (∑ i, m i * g i)^2 -
        ((∑ i, m i * g i ^ 2) * (∑ i, m i) + (∑ i, m i) * ∑ i, m i * g i ^ 2) / 2 := by rw [h]; ring
    _ = _ := by
      rw [sq,sq (∑ i, m i * g i)]
      simp only [Finset.sum_mul_sum,← sum_add_distrib, sum_div, ← sum_sub_distrib]
      unfold pair
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [prod,q]; ring
set_option maxHeartbeats 1200000 in
lemma four : (letI := Classical.propDecidable;
(let μ4 : Fin 4 → ℝ := ![1, 1 / 5, 1 / 5, 18 / 5]
 let U4 : Fin 4 → ℝ := ![1, 1, 1, 1]
 let f4 : Fin 4 → ℝ := ![1, 2, -2, 0]
 let V4 : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ ({U4, f4} : Set (Fin 4 → ℝ))
 let H4 : Fin 4 × Fin 4 → ℝ := fun p => if p.1 = 0 ∧ p.2 = 0 then 1 else 0
 let I4 : (Fin 4 × Fin 4 → ℝ) → ℝ := fun Φ =>
   Finset.univ.sum (fun x : Fin 4 => Finset.univ.sum (fun y : Fin 4 => μ4 x * μ4 y * Φ (x, y)))
 let r4 : ℝ := sInf {t : ℝ | ∃ v ∈ V4, v 0 = 1 ∧
   t = (Finset.univ.erase (0 : Fin 4)).sum (fun x => μ4 x * |v x|)}
 let T4 : Set (Fin 4 × Fin 4 → ℝ) := {Φ : Fin 4 × Fin 4 → ℝ |
   ∃ Φ1 Φ2 : Fin 4 × Fin 4 → ℝ,
     (∀ y : Fin 4, (fun x => Φ1 (x, y)) ∈ V4) ∧
     (∀ x : Fin 4, (fun y => Φ2 (x, y)) ∈ V4) ∧
     (∀ x y : Fin 4, Φ (x, y) = Φ1 (x, y) + Φ2 (x, y))}
 let BV4 : ℝ := sSup {t : ℝ | ∃ Φ ∈ T4, (∀ x y : Fin 4, Φ (x, y) ≤ H4 (x, y)) ∧ t = I4 Φ}
 let Z4 : Fin 4 × Fin 4 → ℝ := fun p =>
   (![![0, 10, 0, 90],
      ![10, 0, 3, 7],
      ![0, 3, 1, 16],
      ![90, 7, 16, 247]] : Fin 4 → Fin 4 → ℝ) p.1 p.2 / 20
 (1 - r4 = (1 / 5 : ℝ)) ∧
 (0 < 1 - r4) ∧
 (∀ x y : Fin 4, 0 ≤ Z4 (x, y) ∧ Z4 (x, y) = Z4 (y, x)) ∧
 (Z4 (0, 0) = 0) ∧
 (∀ x : Fin 4, Finset.univ.sum (fun y : Fin 4 => Z4 (x, y) * U4 y) = 5 * μ4 x) ∧
 (∀ x : Fin 4, Finset.univ.sum (fun y : Fin 4 => Z4 (x, y) * f4 y) = μ4 x) ∧
 (BV4 = 0))) := by
  letI := Classical.propDecidable
  intro m u f V H I r T b Z
  have hm (i) : 0 < m i := by fin_cases i <;> norm_num [m]
  have e (v : Fin 4 → ℝ) : cost 0 m v =
      1/5 * |v 1| + 1/5 * |v 2| + 18/5 * |v 3| := by
    unfold cost
    rw [eq_sub_of_add_eq (sum_erase_add univ (fun i => m i * |v i|) (mem_univ 0))]
    simp [Fin.sum_univ_succ,m]
    <;> ring
  have hf : f ∈ V := Submodule.subset_span (by simp)
  have hr : r = 4/5 := by
    change rad 0 m V = _
    unfold rad
    have h : cost 0 m f = 4/5 := by rw [e]; norm_num [f]
    have mem : (4/5:ℝ) ∈ {t | ∃ v ∈ V, v 0 = 1 ∧ t = cost 0 m v} :=
      ⟨f,hf,rfl,h.symm⟩
    have lo : (4/5:ℝ) ∈ lowerBounds {t | ∃ v ∈ V, v 0 = 1 ∧ t = cost 0 m v} := by
      rintro _ ⟨v,hv,h0,rfl⟩
      obtain ⟨a,c,rfl⟩ := Submodule.mem_span_pair.mp hv
      rw [e]
      norm_num [u,f] at h0 ⊢
      linarith [le_abs_self (a+c*2), neg_le_abs (a+ -(c*2)), le_abs_self a, abs_nonneg a]
    exact le_antisymm (csInf_le ⟨_,lo⟩ mem) (le_csInf ⟨_,mem⟩ lo)
  have z (x y) : 0 ≤ Z (x,y) ∧ Z (x,y) = Z (y,x) := by
    fin_cases x <;> fin_cases y <;> norm_num [Z]
  have z0 : Z (0,0) = 0 := by norm_num [Z]
  have zu (x) : ∑ y, Z (x,y) * u y = 5 * m x := by
    fin_cases x <;> norm_num [Z,u,m,Fin.sum_univ_succ]
  have zf (x) : ∑ y, Z (x,y) * f y = m x := by
    fin_cases x <;> norm_num [Z,f,m,Fin.sum_univ_succ]
  refine ⟨by rw [hr]; norm_num,by rw [hr]; norm_num,z,z0,zu,zf,?_⟩
  have dz : dual m V Z := by
    apply feasible m V Z (fun x y => (z x y).1) (fun x y => (z x y).2)
    intro x v hv
    obtain ⟨a,c,rfl⟩ := Submodule.mem_span_pair.mp hv
    have mu : ∑ y, m y * u y = 5 := by norm_num [m,u,Fin.sum_univ_succ]
    have mf : ∑ y, m y * f y = 1 := by norm_num [m,f,Fin.sum_univ_succ]
    calc
      _ = a * (∑ y, Z (x,y) * u y) + c * (∑ y, Z (x,y) * f y) := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun y _ => by simp; ring
      _ = m x * (a * (∑ y, m y * u y) + c * (∑ y, m y * f y)) := by rw [zu,zf,mu,mf]; ring
      _ = _ := by
        simp only [mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun y _ => by simp; ring
  apply le_antisymm ((weak 0 m V Z dz).trans z0.le)
  have h := minor 0 m V hm 0 (slots V).zero_mem (by intros; simp; split <;> norm_num)
  simpa [pair] using h

end
end MS18
open MS18
set_option maxHeartbeats 600000 in
theorem Conjectures.Goldbach.Ms18DoubleSieveSlotDualityAndFourPointSeparation : (letI := Classical.propDecidable;
(∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (π : Ω) (μ : Ω → ℝ) (V : Submodule ℝ (Ω → ℝ)),
  μ π = 1 →
  (∀ x : Ω, 0 < μ x) →
  (fun _ : Ω => (1 : ℝ)) ∈ V →
  let M : ℝ := Finset.univ.sum μ
  let P : Ω → ℝ := fun x => if x = π then 1 else 0
  let H : Ω × Ω → ℝ := fun p => if p.1 = π ∧ p.2 = π then 1 else 0
  let I : (Ω × Ω → ℝ) → ℝ := fun Φ =>
    Finset.univ.sum (fun x : Ω => Finset.univ.sum (fun y : Ω => μ x * μ y * Φ (x, y)))
  let r : ℝ := sInf {t : ℝ | ∃ v ∈ V, v π = 1 ∧
    t = (Finset.univ.erase π).sum (fun x => μ x * |v x|)}
  let T : Set (Ω × Ω → ℝ) := {Φ : Ω × Ω → ℝ |
    ∃ Φ1 Φ2 : Ω × Ω → ℝ,
      (∀ y : Ω, (fun x => Φ1 (x, y)) ∈ V) ∧
      (∀ x : Ω, (fun y => Φ2 (x, y)) ∈ V) ∧
      (∀ x y : Ω, Φ (x, y) = Φ1 (x, y) + Φ2 (x, y))}
  let BV : ℝ := sSup {t : ℝ | ∃ Φ ∈ T, (∀ x y : Ω, Φ (x, y) ≤ H (x, y)) ∧ t = I Φ}
  let DualFeas : Set (Ω × Ω → ℝ) := {Z : Ω × Ω → ℝ |
    (∀ x y : Ω, 0 ≤ Z (x, y)) ∧
    (∀ Φ ∈ T,
      Finset.univ.sum (fun x : Ω => Finset.univ.sum (fun y : Ω => Z (x, y) * Φ (x, y))) = I Φ)}
  (∀ δ : Ω → ℝ,
    (∀ v ∈ V, Finset.univ.sum (fun x : Ω => μ x * δ x * v x) = 0) →
    (∀ x : Ω, x ≠ π → |δ x| ≤ 1) →
    -δ π ≤ r) ∧
  (∃ δ : Ω → ℝ,
    (∀ v ∈ V, Finset.univ.sum (fun x : Ω => μ x * δ x * v x) = 0) ∧
    (∀ x : Ω, x ≠ π → |δ x| ≤ 1) ∧
    -δ π = r) ∧
  (∀ Z ∈ DualFeas, BV ≤ Z (π, π)) ∧
  (∃ Z ∈ DualFeas, (∀ x y : Ω, Z (x, y) = Z (y, x)) ∧ Z (π, π) = BV) ∧
  (BV ≤ max (0 : ℝ) (1 - r ^ 2)) ∧
  (∀ f ∈ V, f π = 1 →
    let g : Ω → ℝ := fun x => f x - P x
    let μg : ℝ := Finset.univ.sum (fun x : Ω => μ x * g x)
    let μg2 : ℝ := Finset.univ.sum (fun x : Ω => μ x * (g x) ^ 2)
    1 - (μg ^ 2 + M * μg2) ≤ BV ∧ (μg ^ 2 + M * μg2 < 1 → 0 < BV))) ∧
(let μ4 : Fin 4 → ℝ := ![1, 1 / 5, 1 / 5, 18 / 5]
 let U4 : Fin 4 → ℝ := ![1, 1, 1, 1]
 let f4 : Fin 4 → ℝ := ![1, 2, -2, 0]
 let V4 : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ ({U4, f4} : Set (Fin 4 → ℝ))
 let H4 : Fin 4 × Fin 4 → ℝ := fun p => if p.1 = 0 ∧ p.2 = 0 then 1 else 0
 let I4 : (Fin 4 × Fin 4 → ℝ) → ℝ := fun Φ =>
   Finset.univ.sum (fun x : Fin 4 => Finset.univ.sum (fun y : Fin 4 => μ4 x * μ4 y * Φ (x, y)))
 let r4 : ℝ := sInf {t : ℝ | ∃ v ∈ V4, v 0 = 1 ∧
   t = (Finset.univ.erase (0 : Fin 4)).sum (fun x => μ4 x * |v x|)}
 let T4 : Set (Fin 4 × Fin 4 → ℝ) := {Φ : Fin 4 × Fin 4 → ℝ |
   ∃ Φ1 Φ2 : Fin 4 × Fin 4 → ℝ,
     (∀ y : Fin 4, (fun x => Φ1 (x, y)) ∈ V4) ∧
     (∀ x : Fin 4, (fun y => Φ2 (x, y)) ∈ V4) ∧
     (∀ x y : Fin 4, Φ (x, y) = Φ1 (x, y) + Φ2 (x, y))}
 let BV4 : ℝ := sSup {t : ℝ | ∃ Φ ∈ T4, (∀ x y : Fin 4, Φ (x, y) ≤ H4 (x, y)) ∧ t = I4 Φ}
 let Z4 : Fin 4 × Fin 4 → ℝ := fun p =>
   (![![0, 10, 0, 90],
      ![10, 0, 3, 7],
      ![0, 3, 1, 16],
      ![90, 7, 16, 247]] : Fin 4 → Fin 4 → ℝ) p.1 p.2 / 20
 (1 - r4 = (1 / 5 : ℝ)) ∧
 (0 < 1 - r4) ∧
 (∀ x y : Fin 4, 0 ≤ Z4 (x, y) ∧ Z4 (x, y) = Z4 (y, x)) ∧
 (Z4 (0, 0) = 0) ∧
 (∀ x : Fin 4, Finset.univ.sum (fun y : Fin 4 => Z4 (x, y) * U4 y) = 5 * μ4 x) ∧
 (∀ x : Fin 4, Finset.univ.sum (fun y : Fin 4 => Z4 (x, y) * f4 y) = μ4 x) ∧
 (BV4 = 0))) := by
  refine ⟨?_,four⟩
  intro Ω inst dec p m V mp hm hu M P H I r T b D
  have rr := radius p m V mp hm hu
  refine ⟨rr.1,rr.2,weak p m V,strong p m V hm hu,upper p m V mp hm hu,?_⟩
  intro f hf _ g a c
  have h : 1 - (a ^ 2 + M * c) ≤ b := lower p m V mp hm hu f hf P (fun _ => rfl)
  exact ⟨h,fun t => lt_of_lt_of_le (sub_pos.mpr t) h⟩
