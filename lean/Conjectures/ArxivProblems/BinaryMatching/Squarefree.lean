import Conjectures.ArxivProblems.BinaryMatching.Core

/-
来源：GuillaumeBAUD-coder/open-math-agents，完整 BGS 证明；Apache-2.0。
变更：拆分模块、展开二元空间缩写、删除不符合平台静态规则的注释；数学内容保留。
-/
open scoped BigOperators

namespace OMA.BGS

section SqFreeRing

structure SqFreeRing (ι : Type*) where
  coeff : Finset ι → ℚ

namespace SqFreeRing

variable {ι : Type*}

lemma ext {f g : SqFreeRing ι} (h : ∀ S, f.coeff S = g.coeff S) : f = g := by
  cases f; cases g; congr; exact funext h

instance : Zero (SqFreeRing ι) := ⟨⟨fun _ => 0⟩⟩
instance : Add (SqFreeRing ι) := ⟨fun f g => ⟨fun S => f.coeff S + g.coeff S⟩⟩
instance : Neg (SqFreeRing ι) := ⟨fun f => ⟨fun S => -f.coeff S⟩⟩
instance : Sub (SqFreeRing ι) := ⟨fun f g => ⟨fun S => f.coeff S - g.coeff S⟩⟩
instance : SMul ℚ (SqFreeRing ι) := ⟨fun q f => ⟨fun S => q * f.coeff S⟩⟩

@[simp] lemma zero_coeff (S : Finset ι) : (0 : SqFreeRing ι).coeff S = 0 := rfl
@[simp] lemma add_coeff (f g : SqFreeRing ι) (S : Finset ι) :
    (f + g).coeff S = f.coeff S + g.coeff S := rfl
@[simp] lemma neg_coeff (f : SqFreeRing ι) (S : Finset ι) :
    (-f).coeff S = -f.coeff S := rfl
@[simp] lemma sub_coeff (f g : SqFreeRing ι) (S : Finset ι) :
    (f - g).coeff S = f.coeff S - g.coeff S := rfl
@[simp] lemma smul_coeff (q : ℚ) (f : SqFreeRing ι) (S : Finset ι) :
    (q • f).coeff S = q * f.coeff S := rfl

variable [DecidableEq ι]

instance : One (SqFreeRing ι) := ⟨⟨fun S => if S = ∅ then 1 else 0⟩⟩
instance : Mul (SqFreeRing ι) :=
  ⟨fun f g => ⟨fun S => ∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T)⟩⟩

@[simp] lemma one_coeff (S : Finset ι) :
    (1 : SqFreeRing ι).coeff S = if S = ∅ then 1 else 0 := rfl
lemma mul_coeff (f g : SqFreeRing ι) (S : Finset ι) :
    (f * g).coeff S = ∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T) := rfl

lemma mul_comm_aux (f g : SqFreeRing ι) : f * g = g * f := by
  refine SqFreeRing.ext fun S => ?_
  simp only [mul_coeff]
  refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
  · intro T hT; exact Finset.mem_powerset.2 Finset.sdiff_subset
  · intro T₁ hT₁ T₂ hT₂ h
    have h1 := Finset.mem_powerset.1 hT₁
    have h2 := Finset.mem_powerset.1 hT₂
    rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, h]
  · intro T hT
    exact ⟨S \ T, Finset.mem_powerset.2 Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hT)⟩
  · intro T hT
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hT), mul_comm]

lemma mul_assoc_aux (f g h : SqFreeRing ι) : f * g * h = f * (g * h) := by
  refine SqFreeRing.ext fun S => ?_
  simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (p : Σ _ : Finset ι, Finset ι) _ => (⟨p.2, p.1 \ p.2⟩ : Σ _ : Finset ι, Finset ι))
    ?_ ?_ ?_ ?_
  · rintro ⟨U, T⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
    exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 subset_rfl⟩
  · rintro ⟨U₁, T₁⟩ hp₁ ⟨U₂, T₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hd⟩
    have hU : U₁ = U₂ := by
      rw [← Finset.union_sdiff_of_subset hp₁.2, ← Finset.union_sdiff_of_subset hp₂.2, hd]
    subst hU; rfl
  · rintro ⟨T, V⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
    refine ⟨⟨T ∪ V, T⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powerset]
      exact ⟨Finset.union_subset hq.1 (hq.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      have hdisj : Disjoint T V := Finset.disjoint_of_subset_right hq.2 disjoint_sdiff_self_right
      exact Finset.union_sdiff_cancel_left hdisj
  · rintro ⟨U, T⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    have hdiff : (S \ T) \ (U \ T) = S \ U := by
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hxS, hxT⟩, hnot⟩
        exact ⟨hxS, fun hxU => hnot ⟨hxU, hxT⟩⟩
      · rintro ⟨hxS, hxU⟩
        exact ⟨⟨hxS, fun hxT => hxU (hp.2 hxT)⟩, fun h => hxU h.1⟩
    rw [hdiff, mul_assoc]

instance : CommRing (SqFreeRing ι) := {
  add := (· + ·)
  , add_assoc a b c := SqFreeRing.ext fun S => add_assoc _ _ _
  , zero := 0
  , zero_add a := SqFreeRing.ext fun S => zero_add _
  , add_zero a := SqFreeRing.ext fun S => add_zero _
  , nsmul := nsmulRec
  , neg := Neg.neg
  , sub := Sub.sub
  , sub_eq_add_neg a b := SqFreeRing.ext fun S => sub_eq_add_neg _ _
  , zsmul := zsmulRec
  , neg_add_cancel a := SqFreeRing.ext fun S => neg_add_cancel _
  , add_comm a b := SqFreeRing.ext fun S => add_comm _ _
  , mul := (· * ·)
  , left_distrib a b c := SqFreeRing.ext fun S => by
    simp only [add_coeff, mul_coeff, mul_add, Finset.sum_add_distrib]
  , right_distrib a b c := SqFreeRing.ext fun S => by
    simp only [add_coeff, mul_coeff, add_mul, Finset.sum_add_distrib]
  , zero_mul a := SqFreeRing.ext fun S => by simp [mul_coeff]
  , mul_zero a := SqFreeRing.ext fun S => by simp [mul_coeff]
  , mul_assoc := mul_assoc_aux
  , one := 1
  , one_mul a := SqFreeRing.ext fun S => by
    rw [mul_coeff, Finset.sum_eq_single ∅]
    · simp
    · intro T _ hT; simp [hT]
    · intro h; exact (h (Finset.mem_powerset.2 (Finset.empty_subset S))).elim
  , mul_one a := by
    rw [mul_comm_aux]
    refine SqFreeRing.ext fun S => ?_
    rw [mul_coeff, Finset.sum_eq_single ∅]
    · simp
    · intro T _ hT; simp [hT]
    · intro h; exact (h (Finset.mem_powerset.2 (Finset.empty_subset S))).elim
  , mul_comm := mul_comm_aux
}

def toRatHom : ℚ →+* SqFreeRing ι where
  toFun q := ⟨fun S => if S = ∅ then q else 0⟩
  map_one' := rfl
  map_mul' a b := SqFreeRing.ext fun S => by
    rw [mul_coeff, Finset.sum_eq_single ∅]
    · by_cases hS : S = ∅ <;> simp [hS]
    · intro T _ hT; simp [hT]
    · intro h; exact (h (Finset.mem_powerset.2 (Finset.empty_subset S))).elim
  map_zero' := SqFreeRing.ext fun S => by simp
  map_add' a b := SqFreeRing.ext fun S => by by_cases hS : S = ∅ <;> simp [hS]

instance : Algebra ℚ (SqFreeRing ι) where
  smul := (· • ·)
  algebraMap := toRatHom
  commutes' q f := mul_comm _ _
  smul_def' q f := SqFreeRing.ext fun S => by
    rw [smul_coeff, mul_coeff, Finset.sum_eq_single ∅]
    · simp [toRatHom]
    · intro T _ hT; simp [toRatHom, hT]
    · intro h; exact (h (Finset.mem_powerset.2 (Finset.empty_subset S))).elim

lemma zz1q (q : ℚ) (S : Finset ι) :
    (algebraMap ℚ (SqFreeRing ι) q).coeff S = if S = ∅ then q else 0 := rfl

lemma sum_coeff {α : Type*} (s : Finset α) (f : α → SqFreeRing ι) (S : Finset ι) :
    (∑ a ∈ s, f a).coeff S = ∑ a ∈ s, (f a).coeff S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

def mon (A : Finset ι) : SqFreeRing ι := ⟨fun S => if S = A then 1 else 0⟩

def var (i : ι) : SqFreeRing ι := mon {i}

@[simp] lemma mon_coeff (A S : Finset ι) : (mon A).coeff S = if S = A then 1 else 0 := rfl
@[simp] lemma var_coeff (i : ι) (S : Finset ι) : (var i).coeff S = if S = {i} then 1 else 0 := rfl
@[simp] lemma mon_empty : mon (∅ : Finset ι) = 1 := rfl

lemma mon_mul_mon (A B : Finset ι) :
    mon A * mon B = if Disjoint A B then mon (A ∪ B) else 0 := by
  refine SqFreeRing.ext fun S => ?_
  rw [mul_coeff]
  by_cases hAB : Disjoint A B
  · simp only [if_pos hAB, mon_coeff]
    by_cases hAS : A ⊆ S
    · rw [Finset.sum_eq_single A]
      · simp only [↓reduceIte, one_mul]
        by_cases hS : S = A ∪ B
        · subst hS; simp [Finset.union_sdiff_cancel_left hAB]
        · have hne : S \ A ≠ B := fun h => hS (by rw [← h, Finset.union_sdiff_of_subset hAS])
          simp [hS, hne]
      · intro T _ hTA; simp [hTA]
      · intro h; exact (h (Finset.mem_powerset.2 hAS)).elim
    · have hne : S ≠ A ∪ B := fun h => hAS (h ▸ Finset.subset_union_left)
      simp only [if_neg hne]
      refine Finset.sum_eq_zero fun T hT => ?_
      have hTA : T ≠ A := fun h => hAS (h ▸ Finset.mem_powerset.1 hT)
      simp [hTA]
  · simp only [if_neg hAB, zero_coeff]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases hTA : T = A
    · subst hTA
      have hne : S \ T ≠ B := fun h => hAB (h ▸ disjoint_sdiff_self_right)
      simp [hne]
    · simp [hTA]

lemma list_prod_var (w : List ι) :
    (w.map var).prod = if w.Nodup then mon w.toFinset else 0 := by
  induction w with
  | nil => simp [mon_empty]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.nodup_cons, List.toFinset_cons]
    by_cases ht : t.Nodup
    · simp only [if_pos ht, var, mon_mul_mon]
      by_cases ha : a ∈ t
      · simp [ha]
      · simp [ha, ht, Finset.singleton_union]
    · simp [ht]

def coeffEmptyHom : SqFreeRing ι →+* ℚ where
  toFun f := f.coeff ∅
  map_one' := by simp
  map_mul' f g := by simp [mul_coeff]
  map_zero' := rfl
  map_add' f g := rfl

lemma coeffEmpty_pow (f : SqFreeRing ι) (n : ℕ) :
    (f ^ n).coeff ∅ = (f.coeff ∅) ^ n :=
  map_pow coeffEmptyHom f n

lemma zz0b {f g : SqFreeRing ι} {a b : ℕ}
    (hf : ∀ S, S.card < a → f.coeff S = 0)
    (hg : ∀ S, S.card < b → g.coeff S = 0) :
    ∀ S, S.card < a + b → (f * g).coeff S = 0 := by
  intro S hS
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hTS : T ⊆ S := Finset.mem_powerset.1 hT
  have hcard : T.card + (S \ T).card = S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hTS, Nat.add_sub_of_le (Finset.card_le_card hTS)]
  by_cases ha : T.card < a
  · simp [hf T ha]
  · have hb : (S \ T).card < b := by omega
    simp [hg (S \ T) hb]

lemma zz0j {f : SqFreeRing ι} (hf : f.coeff ∅ = 0) :
    ∀ m : ℕ, ∀ S : Finset ι, S.card < m → (f ^ m).coeff S = 0 := by
  intro m
  induction m with
  | zero => intro S hS; omega
  | succ m ih =>
    rw [pow_succ]
    refine zz0b ih fun S hS => ?_
    have h0 : S = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [h0, hf]

lemma zz1x [Fintype ι] {f : SqFreeRing ι} (hf : f.coeff ∅ = 0) :
    f ^ (Fintype.card ι + 1) = 0 := by
  refine SqFreeRing.ext fun S => ?_
  exact zz0j hf (Fintype.card ι + 1) S
    (Nat.lt_succ_of_le (Finset.card_le_univ S))

lemma mul_pow_eq_zero_of_gt [Fintype ι] {a b : SqFreeRing ι}
    (ha : a.coeff ∅ = 0) (hb : b.coeff ∅ = 0) {i j : ℕ} (hij : Fintype.card ι < i + j) :
    a ^ i * b ^ j = 0 := by
  refine SqFreeRing.ext fun S => ?_
  refine zz0b
    (zz0j ha i) (zz0j hb j) S ?_
  exact lt_of_le_of_lt (Finset.card_le_univ S) hij

lemma zz1n [Fintype ι] {u : SqFreeRing ι} (hu : u.coeff ∅ ≠ 0) :
    IsUnit u := by
  let c : ℚ := u.coeff ∅
  let g : SqFreeRing ι := c⁻¹ • u - 1
  have hg : g.coeff ∅ = 0 := by simp [g, c, inv_mul_cancel₀ hu]
  have hu_eq : u = c • (1 + g) := SqFreeRing.ext fun S => by
    simp [g, c]; field_simp [hu]
  let inv_u : SqFreeRing ι :=
    c⁻¹ • ∑ m ∈ Finset.range (Fintype.card ι + 1), (-g) ^ m
  have hgeom : (1 + g) * ∑ m ∈ Finset.range (Fintype.card ι + 1), (-g) ^ m = 1 := by
    have h := geom_sum_mul (-g) (Fintype.card ι + 1)
    have hnilp : (-g) ^ (Fintype.card ι + 1) = 0 :=
      zz1x (by simp [hg])
    rw [hnilp, zero_sub] at h
    have h1 : (∑ m ∈ Finset.range (Fintype.card ι + 1), (-g) ^ m) * (-(1 + g)) = -1 := by
      have hneg : -g - 1 = -(1 + g) := by ring
      rwa [hneg] at h
    have h2 : (1 + g) * ∑ m ∈ Finset.range (Fintype.card ι + 1), (-g) ^ m = 1 := by
      calc (1 + g) * ∑ m ∈ Finset.range (Fintype.card ι + 1), (-g) ^ m
          = -((∑ m ∈ Finset.range (Fintype.card ι + 1), (-g) ^ m) * (-(1 + g))) := by ring
        _ = -(-1) := by rw [h1]
        _ = 1 := by ring
    exact h2
  refine isUnit_iff_exists_inv.2 ⟨inv_u, ?_⟩
  rw [hu_eq]
  change (c • (1 + g)) * (c⁻¹ • ∑ m ∈ Finset.range (Fintype.card ι + 1), (-g) ^ m) = 1
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hu, one_smul, hgeom]

def sfExp [Fintype ι] (g : SqFreeRing ι) : SqFreeRing ι :=
  ∑ m ∈ Finset.range (Fintype.card ι + 1), ((m.factorial : ℚ)⁻¹) • g ^ m

lemma sfExp_zero [Fintype ι] : sfExp (0 : SqFreeRing ι) = 1 := by
  rw [sfExp, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm; simp [zero_pow hm]
  · intro h; exact (h (Finset.mem_range.2 (Nat.succ_pos _))).elim

lemma sfExp_coeff_empty [Fintype ι] {g : SqFreeRing ι} (hg : g.coeff ∅ = 0) :
    (sfExp g).coeff ∅ = 1 := by
  rw [sfExp, sum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm; simp [coeffEmpty_pow, hg, zero_pow hm]
  · intro h; exact (h (Finset.mem_range.2 (Nat.succ_pos _))).elim

lemma sfExp_add [Fintype ι] {a b : SqFreeRing ι} (ha : a.coeff ∅ = 0) (hb : b.coeff ∅ = 0) :
    sfExp (a + b) = sfExp a * sfExp b := by
  let M := Fintype.card ι
  rw [sfExp, sfExp, sfExp, Finset.sum_mul]
  have h1 : ∀ m ∈ Finset.range (M + 1),
      ((m.factorial : ℚ)⁻¹) • (a + b) ^ m =
      ∑ i ∈ Finset.range (m + 1),
        (((i.factorial : ℚ)⁻¹) • a ^ i) * ((((m - i).factorial : ℚ)⁻¹) • b ^ (m - i)) := by
    intro m _
    rw [add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hch_mul : a ^ i * b ^ (m - i) * (m.choose i : SqFreeRing ι) =
        (m.choose i : ℚ) • (a ^ i * b ^ (m - i)) := by
      rw [Algebra.smul_def, mul_comm]
      congr 1
      simp
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hch_mul, smul_smul]
    congr 1
    have hch := Nat.choose_mul_factorial_mul_factorial him
    have hf1 : (i.factorial : ℚ) ≠ 0 := by positivity
    have hf2 : ((m - i).factorial : ℚ) ≠ 0 := by positivity
    have hfm : (m.factorial : ℚ) ≠ 0 := by positivity
    have hq : (m.choose i : ℚ) * (i.factorial : ℚ) * ((m - i).factorial : ℚ) = (m.factorial : ℚ) := by
      exact_mod_cast hch
    field_simp [hf1, hf2, hfm]
    linarith
  rw [Finset.sum_congr rfl h1]
  have hprod :
      (∑ i ∈ Finset.range (M + 1),
        (((i.factorial : ℚ)⁻¹) • a ^ i) *
          ∑ j ∈ Finset.range (M + 1), ((j.factorial : ℚ)⁻¹) • b ^ j) =
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        (((p.1.factorial : ℚ)⁻¹) • a ^ p.1) * (((p.2.factorial : ℚ)⁻¹) • b ^ p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hprod]
  have hsigma :
      (∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1),
        (((i.factorial : ℚ)⁻¹) • a ^ i) * ((((m - i).factorial : ℚ)⁻¹) • b ^ (m - i))) =
      ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p => p.1 + p.2 ≤ M),
        (((p.1.factorial : ℚ)⁻¹) • a ^ p.1) * (((p.2.factorial : ℚ)⁻¹) • b ^ p.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨m, i⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨m₁, i₁⟩ hp₁ ⟨m₂, i₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      simp only [Prod.mk.injEq] at heq
      have hi : i₁ = i₂ := heq.1
      have hm : m₁ = m₂ := by omega
      subst hi; subst hm; rfl
    · rintro ⟨i, j⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      refine ⟨⟨i + j, i⟩, by simp [Finset.mem_range]; omega, by simp⟩
    · rintro ⟨m, i⟩ _; rfl
  rw [hsigma]
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro p hp hnot
  simp only [Finset.mem_filter, hp, true_and, not_le] at hnot
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_pow_eq_zero_of_gt ha hb hnot,
    smul_zero, smul_zero]

lemma sfExp_mul_neg [Fintype ι] {a : SqFreeRing ι} (ha : a.coeff ∅ = 0) :
    sfExp a * sfExp (-a) = 1 := by
  rw [← sfExp_add ha (by simp [ha]), add_neg_cancel, sfExp_zero]

lemma zz0d {α : Type*} [Fintype α] [DecidableEq α]
    {X : Matrix α α (SqFreeRing ι)} (hX : ∀ x y, (X x y).coeff ∅ = 0) :
    ∀ m : ℕ, ∀ x y : α, ∀ S : Finset ι, S.card < m → ((X ^ m) x y).coeff S = 0 := by
  intro m
  induction m with
  | zero => intro _ _ _ h; omega
  | succ m ih =>
    intro x y S hS
    rw [pow_succ, Matrix.mul_apply, sum_coeff]
    refine Finset.sum_eq_zero fun z _ => ?_
    refine zz0b (ih x z) (fun T hT => ?_) S hS
    have h0 : T = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [h0, hX z y]

lemma zz21 [Fintype ι] {α : Type*} [Fintype α] [DecidableEq α]
    {X : Matrix α α (SqFreeRing ι)} (hX : ∀ x y, (X x y).coeff ∅ = 0) :
    X ^ (Fintype.card ι + 1) = 0 := by
  refine Matrix.ext fun x y => SqFreeRing.ext fun S => ?_
  exact zz0d hX (Fintype.card ι + 1) x y S
    (Nat.lt_succ_of_le (Finset.card_le_univ S))

lemma zz2a [Fintype ι] {f : SqFreeRing ι} (hf : f.coeff ∅ = 0) :
    ∀ (m : ℕ) (S : Finset ι),
      (f ^ m).coeff S =
        ∑ tup ∈ (Finset.univ : Finset (Fin m → Finset ι)).filter
          (fun tup => (∀ j, (tup j).Nonempty) ∧
            (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (tup j₁) (tup j₂)) ∧
            Finset.univ.biUnion tup = S),
          ∏ j : Fin m, f.coeff (tup j) := by
  intro m
  induction m with
  | zero =>
    intro S
    by_cases hS : S = ∅
    · subst hS
      have hfilt : (Finset.univ : Finset (Fin 0 → Finset ι)).filter
          (fun tup => (∀ j, (tup j).Nonempty) ∧
            (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (tup j₁) (tup j₂)) ∧
            Finset.univ.biUnion tup = ∅) = Finset.univ := by
        ext tup; simp
      rw [hfilt]
      simp
    · have hfilt : (Finset.univ : Finset (Fin 0 → Finset ι)).filter
          (fun tup => (∀ j, (tup j).Nonempty) ∧
            (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (tup j₁) (tup j₂)) ∧
            Finset.univ.biUnion tup = S) = ∅ := by
        ext tup; simp [Ne.symm hS]
      rw [hfilt]
      simp [hS]
  | succ m ih =>
    intro S
    rw [pow_succ, mul_coeff]
    have hsplit :
        (∑ T ∈ S.powerset, (f ^ m).coeff T * f.coeff (S \ T)) =
        ∑ T ∈ S.powerset.filter (fun T => (S \ T).Nonempty),
          (∑ tup ∈ (Finset.univ : Finset (Fin m → Finset ι)).filter
            (fun tup => (∀ j, (tup j).Nonempty) ∧
              (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (tup j₁) (tup j₂)) ∧
              Finset.univ.biUnion tup = T),
            ∏ j : Fin m, f.coeff (tup j)) * f.coeff (S \ T) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun T => (S \ T).Nonempty) S.powerset)]
      · refine Finset.sum_congr rfl fun T _ => by rw [ih T]
      · intro T hT hnot
        simp only [Finset.mem_filter, hT, true_and, Finset.not_nonempty_iff_eq_empty] at hnot
        rw [hnot, hf, mul_zero]
    rw [hsplit]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p _ => Fin.snoc p.2 (S \ p.1))
      ?_ ?_ ?_ ?_
    · rintro ⟨T, tup⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨hTS, hST_ne⟩, hne, hdisj, hbiu⟩
      refine ⟨fun j => ?_, ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_ j
        · simpa using hST_ne
        · intro k; simpa using hne k
      · intro j₁ j₂ hne_j
        revert hne_j
        refine Fin.lastCases ?_ ?_ j₁ <;> refine Fin.lastCases ?_ ?_ j₂
        · intro hne_j; exact (hne_j rfl).elim
        · intro k _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          have hsub : tup k ⊆ T := by
            rw [← hbiu]; exact Finset.subset_biUnion_of_mem tup (Finset.mem_univ k)
          exact Finset.disjoint_of_subset_right hsub disjoint_sdiff_self_left
        · intro k _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          have hsub : tup k ⊆ T := by
            rw [← hbiu]; exact Finset.subset_biUnion_of_mem tup (Finset.mem_univ k)
          exact Finset.disjoint_of_subset_left hsub disjoint_sdiff_self_right
        · intro k₁ k₂ hne'
          simp only [Fin.snoc_castSucc]
          exact hdisj k₂ k₁ fun h => hne' (by rw [h])
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩
          revert hj
          refine Fin.lastCases ?_ ?_ j
          · intro hj; simp only [Fin.snoc_last] at hj; exact (Finset.mem_sdiff.1 hj).1
          · intro k hj
            simp only [Fin.snoc_castSucc] at hj
            exact hTS (hbiu ▸ Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, hj⟩)
        · intro hxS
          by_cases hxT : x ∈ T
          · rw [← hbiu] at hxT
            obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.1 hxT
            exact ⟨k.castSucc, by simpa using hxk⟩
          · exact ⟨Fin.last m, by simpa using Finset.mem_sdiff.2 ⟨hxS, hxT⟩⟩
    · rintro ⟨T₁, tup₁⟩ hp₁ ⟨T₂, tup₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_univ, true_and] at hp₁ hp₂
      have hlast : S \ T₁ = S \ T₂ := by
        have := congrFun heq (Fin.last m)
        simpa using this
      have hT : T₁ = T₂ := by
        rw [← Finset.sdiff_sdiff_eq_self hp₁.1.1, ← Finset.sdiff_sdiff_eq_self hp₂.1.1, hlast]
      subst hT
      have htup : tup₁ = tup₂ := by
        ext k x
        have := congrFun heq k.castSucc
        simpa using congrArg (x ∈ ·) this
      subst htup; rfl
    · intro tup htup
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htup
      rcases htup with ⟨hne, hdisj, hbiu⟩
      let tup' : Fin m → Finset ι := fun k => tup k.castSucc
      let T : Finset ι := Finset.univ.biUnion tup'
      have hTS : T ⊆ S := by
        rw [← hbiu]
        intro x hx
        obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.1 hx
        exact Finset.mem_biUnion.2 ⟨k.castSucc, Finset.mem_univ _, hxk⟩
      have hST_eq : S \ T = tup (Fin.last m) := by
        ext x
        simp only [Finset.mem_sdiff, T, Finset.mem_biUnion, Finset.mem_univ, true_and, tup']
        rw [← hbiu, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨j, _, hxj⟩, hnot⟩
          refine Fin.lastCases (fun h => h) (fun k h => (hnot ⟨k, h⟩).elim) j hxj
        · intro hx
          refine ⟨⟨Fin.last m, Finset.mem_univ _, hx⟩, ?_⟩
          rintro ⟨k, hxk⟩
          exact Finset.disjoint_left.1 (hdisj k.castSucc (Fin.last m) (Fin.castSucc_ne_last k)) hxk hx
      refine ⟨⟨T, tup'⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_univ, true_and]
        refine ⟨⟨hTS, hST_eq ▸ hne (Fin.last m)⟩, fun k => hne k.castSucc,
          fun k₁ k₂ hk => hdisj _ _ (fun h => hk (Fin.castSucc_injective m h)), rfl⟩
      · ext j x
        refine Fin.lastCases ?_ ?_ j
        · simp [hST_eq]
        · intro k; simp [tup']
    · rintro ⟨T, tup⟩ _
      rw [Fin.prod_univ_castSucc]
      simp

def partitionsOf [Fintype ι] (m : ℕ) : Finset (Finset (Finset ι)) :=
  (Finset.univ : Finset (Finset ι)).powerset.filter fun π =>
    π.card = m ∧ (∀ B ∈ π, B.Nonempty) ∧
      Set.Pairwise (π : Set (Finset ι)) Disjoint ∧
      π.biUnion id = Finset.univ

lemma sfExp_coeff_univ [Fintype ι] {Λ : SqFreeRing ι} (hΛ : Λ.coeff ∅ = 0)
    (hM : 1 ≤ Fintype.card ι) :
    (sfExp Λ).coeff Finset.univ =
      Λ.coeff Finset.univ +
      ∑ m ∈ Finset.Icc 2 (Fintype.card ι),
        ∑ π ∈ partitionsOf (ι := ι) m, ∏ B ∈ π, Λ.coeff B := by
  let M := Fintype.card ι
  rw [sfExp, sum_coeff]
  have h0 : ((0 : ℕ).factorial : ℚ)⁻¹ * (Λ ^ 0).coeff Finset.univ = 0 := by
    have hne : (Finset.univ : Finset ι) ≠ ∅ := by
      intro h; have := congrArg Finset.card h; simp at this; omega
    simp [hne]
  have h1 : ((1 : ℕ).factorial : ℚ)⁻¹ * (Λ ^ 1).coeff Finset.univ = Λ.coeff Finset.univ := by
    simp
  have hrange : Finset.range (M + 1) = insert 0 (insert 1 (Finset.Icc 2 M)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp only [smul_coeff, h0, h1, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [zz2a hΛ m Finset.univ]
  let Tups := (Finset.univ : Finset (Fin m → Finset ι)).filter
    (fun tup => (∀ j, (tup j).Nonempty) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (tup j₁) (tup j₂)) ∧
      Finset.univ.biUnion tup = Finset.univ)
  have hmap : ∀ tup ∈ Tups, Finset.univ.image tup ∈ partitionsOf (ι := ι) m := by
    intro tup htup
    simp only [Tups, Finset.mem_filter, Finset.mem_univ, true_and] at htup
    rcases htup with ⟨hne, hdisj, hbiu⟩
    have hinj : Function.Injective tup := by
      intro j₁ j₂ heq
      by_contra hne_j
      have hd := hdisj j₁ j₂ hne_j
      rw [heq, disjoint_self] at hd
      exact (hne j₂).ne_empty (Finset.bot_eq_empty ▸ hd)
    simp only [partitionsOf, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro B hB
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hB
      exact hne j
    · intro B₁ hB₁ B₂ hB₂ hneB
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.1 hB₁
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.1 hB₂
      exact hdisj j₁ j₂ fun h => hneB (by rw [h])
    · ext x
      rw [← hbiu]
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
      exact ⟨fun ⟨B, ⟨j, hj⟩, hxB⟩ => ⟨j, hj ▸ hxB⟩, fun ⟨j, hxj⟩ => ⟨tup j, ⟨j, rfl⟩, hxj⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hπ_prop := (Finset.mem_filter.1 hπ).2
  rcases hπ_prop with ⟨hπ_card, hπ_ne, hπ_disj, hπ_biu⟩
  have hval : ∀ tup ∈ Tups.filter (fun tup => Finset.univ.image tup = π),
      (∏ j : Fin m, Λ.coeff (tup j)) = ∏ B ∈ π, Λ.coeff B := by
    intro tup htup
    rw [Finset.mem_filter] at htup
    rcases htup with ⟨hT, himg⟩
    simp only [Tups, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have hinj : Function.Injective tup := by
      intro j₁ j₂ heq
      by_contra hne_j
      have hd := hT.2.1 j₁ j₂ hne_j
      rw [heq, disjoint_self] at hd
      exact (hT.1 j₂).ne_empty (Finset.bot_eq_empty ▸ hd)
    rw [← himg, Finset.prod_image fun a _ b _ h => hinj h]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  
  have hfib_card : (Tups.filter (fun tup => Finset.univ.image tup = π)).card = m.factorial := by
    have hcard_eq : Fintype.card (Fin m ≃ π) = m.factorial := by
      have eπ : π ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hπ_card])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) eπ),
        Fintype.card_perm, Fintype.card_fin]
    rw [← hcard_eq]
    refine Finset.card_bij (fun (tup : Fin m → Finset ι) htup =>
      Equiv.ofBijective (fun j => ⟨tup j, by
        rw [← (Finset.mem_filter.1 htup).2]; exact Finset.mem_image_of_mem tup (Finset.mem_univ j)⟩)
        (by
          have hT := (Finset.mem_filter.1 (Finset.mem_filter.1 htup).1).2
          have himg := (Finset.mem_filter.1 htup).2
          have hinj : Function.Injective tup := by
            intro j₁ j₂ heq
            by_contra hne_j
            have hd := hT.2.1 j₁ j₂ hne_j
            rw [heq, disjoint_self] at hd
            exact (hT.1 j₂).ne_empty (Finset.bot_eq_empty ▸ hd)
          refine ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨B, hB⟩ => ?_⟩
          rw [← himg] at hB
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hB
          exact ⟨j, rfl⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro tup₁ _ tup₂ _ heq
      funext j
      exact congrArg (fun (e : Fin m ≃ π) => (e j).1) heq
    · intro e _
      refine ⟨fun j => (e j).1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Tups, Finset.mem_univ, true_and]
        have himg : Finset.univ.image (fun j => (e j).1) = π := by
          ext B
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).2, fun hB => ⟨e.symm ⟨B, hB⟩, by simp⟩⟩
        refine ⟨⟨fun j => hπ_ne _ (e j).2, fun j₁ j₂ hne => ?_, ?_⟩, himg⟩
        · exact hπ_disj (e j₁).2 (e j₂).2 fun h => hne (e.injective (Subtype.ext h))
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          have hx : x ∈ π.biUnion id := by rw [hπ_biu]; exact Finset.mem_univ x
          obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.1 hx
          exact ⟨e.symm ⟨B, hB⟩, by simpa using hxB⟩
      · ext j; rfl
  rw [hfib_card, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

lemma zz29 [Fintype ι] {Λ : SqFreeRing ι} (hΛ : Λ.coeff ∅ = 0)
    (hM : 1 ≤ Fintype.card ι)
    (hprop : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ → Val2Ge S.card (Λ.coeff S))
    (huniv : Val2Eq (Fintype.card ι - 1) (Λ.coeff Finset.univ)) :
    Val2Eq (Fintype.card ι - 1) ((sfExp Λ).coeff Finset.univ) := by
  rw [sfExp_coeff_univ hΛ hM]
  have hM_eq : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel hM
  refine val2Eq_add_val2Ge huniv ?_
  rw [hM_eq]
  refine val2Ge_sum _ _ _ fun m hm => ?_
  have hm2 : 2 ≤ m := (Finset.mem_Icc.1 hm).1
  refine val2Ge_sum _ _ _ fun π hπ => ?_
  rcases (Finset.mem_filter.1 hπ).2 with ⟨hπ_card, hπ_ne, hπ_disj, hπ_biu⟩
  have hsum_card : ∑ B ∈ π, B.card = Fintype.card ι := by
    rw [← Finset.card_biUnion hπ_disj]
    change (π.biUnion id).card = Fintype.card ι
    rw [hπ_biu, Finset.card_univ]
  rw [← hsum_card]
  refine val2Ge_prod π Finset.card (fun B => Λ.coeff B) fun B hB => ?_
  refine hprop B (hπ_ne B hB) ?_
  intro hBuniv
  have hlt : 1 < π.card := by omega
  obtain ⟨B₁, hB₁, B₂, hB₂, hne12⟩ := Finset.one_lt_card.1 hlt
  have hex : ∃ B' ∈ π, B' ≠ B := by
    by_cases h : B₁ = B
    · exact ⟨B₂, hB₂, fun h2 => hne12 (h.trans h2.symm)⟩
    · exact ⟨B₁, hB₁, h⟩
  obtain ⟨B', hB', hne⟩ := hex
  have hdisj := hπ_disj hB hB' hne.symm
  rw [hBuniv] at hdisj
  obtain ⟨x, hx⟩ := hπ_ne B' hB'
  exact Finset.disjoint_left.1 hdisj (Finset.mem_univ x) hx

end SqFreeRing
end SqFreeRing

end OMA.BGS
