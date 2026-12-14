import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LinearRigidity
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LinearIteration

open Finset

namespace BilateralAnchor.Linear

def Solid (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z : ℕ, x ≤ z → z ≤ y → z ∈ S

theorem Solid.inter {S T : Finset ℕ} (hs : Solid S) (ht : Solid T) : Solid (S ∩ T) := by
  intro x hx y hy z hxz hzy
  exact mem_inter.mpr ⟨hs x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 z hxz hzy,
    ht x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 z hxz hzy⟩

theorem Solid.eq_Icc {S : Finset ℕ} (hs : Solid S) (h : S.Nonempty) :
    S = Icc (S.min' h) (S.max' h) := by
  ext x
  rw [mem_Icc]
  exact ⟨fun hx => ⟨S.min'_le _ hx,S.le_max' _ hx⟩,
    fun hx => hs _ (S.min'_mem h) _ (S.max'_mem h) _ hx.1 hx.2⟩

structure Windows {ι : Type*} (s : Finset ι) (I : ι → Finset ℕ) : Prop where
  solid : ∀ j ∈ s, Solid (I j)
  unique : ∀ j ∈ s, ∀ k ∈ s, ∀ x ∈ I j, x ∈ I k → j = k

variable {ι : Type*} {s : Finset ι} {I J : ι → Finset ℕ}

def slice (Y m : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range Y).filter fun x => m*x ∈ S

theorem Windows.slice (h : Windows s I) (Y m : ℕ) :
    Windows s (fun j => BilateralAnchor.Linear.slice Y m (I j)) where
  solid := by
    intro j hj x hx y hy z hxz hzy
    obtain ⟨hx₀,hx₁⟩ := mem_filter.mp hx
    obtain ⟨hy₀,hy₁⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_range.mpr (hzy.trans_lt (mem_range.mp hy₀)),?_⟩
    exact h.solid j hj _ hx₁ _ hy₁ _ (Nat.mul_le_mul_left _ hxz) (Nat.mul_le_mul_left _ hzy)
  unique := fun j hj k hk x hx hx' =>
    h.unique j hj k hk _ (mem_filter.mp hx).2 (mem_filter.mp hx').2

private def starts (S T : Finset ℕ) : Prop :=
  ∃ x ∈ S, x ∈ T ∧ ∀ y ∈ S, x ≤ y

private theorem starts_or {S T : Finset ℕ} (hs : Solid S) (ht : Solid T)
    (h : (S ∩ T).Nonempty) : starts S T ∨ starts T S := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨hz',hz''⟩ := mem_inter.mp hz
  have h₁ : S.Nonempty := ⟨z,hz'⟩
  have h₂ : T.Nonempty := ⟨z,hz''⟩
  rcases le_total (S.min' h₁) (T.min' h₂) with hle|hle
  · exact Or.inr ⟨_,T.min'_mem h₂,hs _ (S.min'_mem h₁) z hz' _ hle
      (T.min'_le _ hz''),fun y hy => T.min'_le y hy⟩
  · exact Or.inl ⟨_,S.min'_mem h₁,ht _ (T.min'_mem h₂) z hz'' _ hle
      (S.min'_le _ hz'),fun y hy => S.min'_le y hy⟩

private theorem starts_unique (h : Windows s J) {S : Finset ℕ}
    {j k : ι} (hj : j ∈ s) (hk : k ∈ s)
    (ha : starts S (J j)) (hb : starts S (J k)) : j = k := by
  obtain ⟨x,hx,hx',hx₀⟩ := ha
  obtain ⟨y,hy,hy',hy₀⟩ := hb
  have hxy := le_antisymm (hx₀ _ hy) (hy₀ _ hx)
  exact h.unique j hj k hk _ hx' (hxy.symm ▸ hy')

theorem Windows.overlaps (h : Windows s I) (h' : Windows s J) :
    ((s ×ˢ s).filter fun p => (I p.1 ∩ J p.2).Nonempty).card ≤ 2*s.card := by
  classical
  let A := (s ×ˢ s).filter fun p => starts (I p.1) (J p.2)
  let B := (s ×ˢ s).filter fun p => starts (J p.2) (I p.1)
  have ha : A.card ≤ s.card := by
    refine card_le_card_of_injOn Prod.fst (fun p hp =>
      (mem_product.mp (mem_filter.mp hp).1).1) ?_
    intro p hp q hq he
    obtain ⟨hp',hp''⟩ := mem_filter.mp hp
    obtain ⟨hq',hq''⟩ := mem_filter.mp hq
    rw [he] at hp''
    exact Prod.ext he (starts_unique h' (mem_product.mp hp').2 (mem_product.mp hq').2 hp'' hq'')
  have hb : B.card ≤ s.card := by
    refine card_le_card_of_injOn Prod.snd (fun p hp =>
      (mem_product.mp (mem_filter.mp hp).1).2) ?_
    intro p hp q hq he
    obtain ⟨hp',hp''⟩ := mem_filter.mp hp
    obtain ⟨hq',hq''⟩ := mem_filter.mp hq
    rw [he] at hp''
    exact Prod.ext (starts_unique h (mem_product.mp hp').1 (mem_product.mp hq').1 hp'' hq'') he
  rw [two_mul]
  refine (card_le_card ?_).trans ((card_union_le A B).trans (Nat.add_le_add ha hb))
  intro p hp
  obtain ⟨hp',hp''⟩ := mem_filter.mp hp
  obtain ⟨hj,hk⟩ := mem_product.mp hp'
  rcases starts_or (h.solid _ hj) (h'.solid _ hk) hp'' with hl|hr
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hp',hl⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp',hr⟩))

end BilateralAnchor.Linear

open Finset
open scoped ComplexConjugate

namespace BilateralAnchor.Linear

noncomputable def wave (r : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * r)

theorem norm_wave (r : ℝ) : ‖wave r‖ = 1 := by
  have he : 2 * Real.pi * Complex.I * r = Complex.I * ((2 * Real.pi * r : ℝ) : ℂ) := by
    push_cast
    ring
  rw [wave, he, Complex.norm_exp_I_mul_ofReal]

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  rw [wave,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

theorem wave_int (z : ℤ) : wave z = 1 := by
  rw [wave, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

theorem wave_sub (x y : ℝ) : wave (x-y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg,wave_add]
  simp only [wave,Complex.ofReal_neg,mul_neg,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,map_ofNat]
  ring_nf

theorem wave_pow (x : ℝ) (n : ℕ) : wave (n*x) = wave x ^ n := by
  rw [wave,wave,← Complex.exp_nat_mul]
  push_cast
  ring_nf

private theorem wave_round (θ : ℝ) : |θ-round θ| ≤ ‖wave θ - 1‖ := by
  let x := θ-round θ
  have hx : |x| ≤ 1/2 := abs_sub_round θ
  have hπ := Real.pi_pos
  have hp : |Real.pi*x| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hπ]
    linarith only [mul_le_mul_of_nonneg_left hx hπ.le]
  have hw : wave θ = wave x := by
    calc
      _ = wave (x+round θ) := by simp [x]
      _ = _ := by rw [wave_add,wave_int,mul_one]
  have he : 2 * Real.pi * Complex.I * x = Complex.I * ((2 * (Real.pi*x) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hw,wave,he,Complex.norm_exp_I_mul_ofReal_sub_one,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 4*|x| := by change |x| ≤ _; linarith [abs_nonneg x]
    _ = 2*(2/Real.pi * |Real.pi*x|) := by
      rw [abs_mul, abs_of_pos hπ]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hp) zero_le_two

theorem geometric_far (S : Finset ℕ) (hs : Solid S) (θ ε : ℝ)
    (hε : 0 < ε) (hf : ¬ Near θ ε) : ‖∑ l ∈ S, wave (l*θ)‖ ≤ 2/ε := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp only [sum_empty,norm_zero]; positivity
  have hweak : ε ≤ ‖wave θ - 1‖ :=
    le_of_not_ge (fun h => hf ⟨round θ,(wave_round θ).trans h⟩)
  have hi : S = Ico (S.min' hne) (S.max' hne+1) := by
    ext x
    rw [mem_Ico,Nat.lt_succ_iff]
    exact ⟨fun hx => ⟨S.min'_le _ hx,S.le_max' _ hx⟩,
      fun hx => hs _ (S.min'_mem hne) _ (S.max'_mem hne) _ hx.1 hx.2⟩
  rw [le_div_iff₀ hε]
  refine (mul_le_mul_of_nonneg_left hweak (norm_nonneg _)).trans ?_
  simp_rw [wave_pow]
  rw [← norm_mul,hi,geom_sum_Ico_mul _ (Nat.le_succ_of_le (S.min'_le _ (S.max'_mem hne)))]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_pow,norm_wave,one_pow]
  norm_num

end BilateralAnchor.Linear

open Finset
open scoped Classical

namespace BilateralAnchor.Linear

noncomputable def hits (M X m n : ℕ) (S T : Finset ℕ) (θ ε : ℝ) :=
  (range (2*M*X)).filter fun y => y/n ∈ S ∧ y/m ∈ T ∧ Near θ ε

private theorem rounded_mem (m n x y z : ℕ) (S : Finset ℕ)
    (hn : 0 < n) (hs : Solid S) (hx : m*x ∈ S) (hy : m*y ∈ S)
    (hz : z ∈ Ico (m*n*x) (m*n*y)) : z/n ∈ S := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hz
  rw [mul_right_comm] at h₁ h₂
  exact hs _ hx _ hy _ ((Nat.le_div_iff_mul_le hn).mpr h₁)
    ((Nat.div_lt_iff_lt_mul hn).mpr h₂).le

private theorem hits_many (M X Y m n : ℕ) (S T : Finset ℕ) (θ ε : ℝ)
    (hm : m ∈ band M) (hn : n ∈ band M) (hs : Solid S) (ht : Solid T)
    (hS : S ⊆ range X) (hθ : Near θ ε) :
    M^2*(slice Y m S ∩ slice Y n T).card ≤
      (hits M X m n S T θ ε).card + M^2 := by
  let R := slice Y m S ∩ slice Y n T
  change M^2*R.card ≤ _
  rcases R.eq_empty_or_nonempty with he | h
  · simp [he]
  let x := R.min' h
  let y := R.max' h
  have hx : x ∈ R := R.min'_mem h
  have hy : y ∈ R := R.max'_mem h
  have hw : R ⊆ Icc x y :=
    fun i hi => mem_Icc.mpr ⟨R.min'_le _ hi,R.le_max' _ hi⟩
  have hp : 0 < m := by obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm; omega
  have hp' : 0 < n := by obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn; omega
  have hz : Ico (m*n*x) (m*n*y) ⊆ hits M X m n S T θ ε := by
    intro z hzx
    have h₁ := rounded_mem m n x y z S hp' hs
      (mem_filter.mp (mem_inter.mp hx).1).2 (mem_filter.mp (mem_inter.mp hy).1).2 hzx
    have h₂ := rounded_mem n m x y z T hp ht
      (mem_filter.mp (mem_inter.mp hx).2).2 (mem_filter.mp (mem_inter.mp hy).2).2
      (by rw [mul_comm n m]; exact hzx)
    refine mem_filter.mpr ⟨mem_range.mpr ?_,h₁,h₂,hθ⟩
    have hu := (Nat.div_lt_iff_lt_mul hp').mp (mem_range.mp (hS h₁))
    exact hu.trans_le ((Nat.mul_le_mul_left _ (mem_Ico.mp hn).2.le).trans (mul_comm ..).le)
  have hw' := card_le_card hw
  have hz' := card_le_card hz
  rw [Nat.card_Icc] at hw'
  rw [Nat.card_Ico,← Nat.mul_sub] at hz'
  have hmn : M^2 ≤ m*n := by
    rw [sq]
    exact Nat.mul_le_mul (mem_Ico.mp hm).1 (mem_Ico.mp hn).1
  calc
    _ ≤ M^2 * (y-x+1) := Nat.mul_le_mul_left _ (by omega)
    _ = M^2 * (y-x) + M^2 := by ring
    _ ≤ _ := Nat.add_le_add_right ((Nat.mul_le_mul_right _ hmn).trans hz') _

theorem broaden (M X Y m n : ℕ) (S T : Finset ℕ) (θ ε : ℝ)
    (hm : m ∈ band M) (hn : n ∈ band M) (hs : Solid S) (ht : Solid T)
    (hS : S ⊆ range X) (hε : 0 < ε) :
    (M:ℝ)^2 * ‖∑ l ∈ slice Y m S ∩ slice Y n T, wave (l*θ)‖ ≤
      (hits M X m n S T θ ε).card +
        (if (slice Y m S ∩ slice Y n T).Nonempty then (M:ℝ)^2 * (1+2/ε) else 0) := by
  split
  next h =>
    by_cases hθ : Near θ ε
    · have h₀ : (M:ℝ)^2*(slice Y m S ∩ slice Y n T).card ≤
          (hits M X m n S T θ ε).card + (M:ℝ)^2 := by
        exact_mod_cast hits_many M X Y m n S T θ ε hm hn hs ht hS hθ
      apply le_trans _ (h₀.trans (add_le_add le_rfl
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))))
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
      simp only [norm_wave,sum_const,nsmul_eq_mul,mul_one]
      exact le_rfl
    have hso (a : ℕ) (P : Finset ℕ) (hs' : Solid P) : Solid (slice Y a P) := by
      intro x hx y hy z hxz hzy
      obtain ⟨_,h₁⟩ := mem_filter.mp hx
      obtain ⟨hy',h₂⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_range.mpr (hzy.trans_lt (mem_range.mp hy')),
        hs' _ h₁ _ h₂ _ (Nat.mul_le_mul_left _ hxz) (Nat.mul_le_mul_left _ hzy)⟩
    refine le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (geometric_far _ ((hso m S hs).inter (hso n T ht)) θ ε hε hθ).trans
      (le_add_of_nonneg_left zero_le_one)
  next h =>
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty,norm_zero,mul_zero]
    positivity

end BilateralAnchor.Linear

open Finset
open scoped Classical

namespace BilateralAnchor.Linear

variable {ι : Type*}

noncomputable def cross (Y : ℕ) (s : Finset ι) (I : ι → Finset ℕ)
    (α : ι → ℝ) (m n : ℕ) : ℝ :=
  ∑ p ∈ s ×ˢ s, ‖∑ l ∈ slice Y m (I p.1) ∩ slice Y n (I p.2),
    wave (l*(m*α p.1-n*α p.2))‖

noncomputable def incidence (Y M : ℕ) (ε : ℝ) (g : ℕ → ℝ) (U : Finset ℕ) : ℕ :=
  ∑ y ∈ range Y, ∑ m ∈ band M, (adj M ε g U y m).card

private theorem cross_bound (M X Y m n : ℕ) (hm : m ∈ band M) (hn : n ∈ band M)
    (s : Finset ι) (I : ι → Finset ℕ) (α : ι → ℝ) (U : Finset ℕ) (g : ℕ → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hw : Windows s I) (hu : U ⊆ range X)
    (hg : ∀ j ∈ s, ∀ x ∈ I j, x ∈ U ∧ g x = α j) :
    (M:ℝ)^2 * cross Y s I α m n ≤
      ((range (2*M*X)).filter fun y => n ∈ adj M ε g U y m).card +
      2*s.card*((M:ℝ)^2 * (1+2/ε)) := by
  let F (p : ι × ι) := hits M X m n (I p.1) (I p.2) (m*α p.1-n*α p.2) ε
  have hd : (↑(s ×ˢ s : Finset (ι × ι)) : Set (ι × ι)).PairwiseDisjoint F := by
    intro p hp q hq hne
    refine disjoint_left.mpr ?_
    intro y hyp hyq
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
    obtain ⟨h₁,h₂,_⟩ := (mem_filter.mp hyp).2
    obtain ⟨h₃,h₄,_⟩ := (mem_filter.mp hyq).2
    exact hne (Prod.ext (hw.unique _ hp₁ _ hq₁ _ h₁ h₃) (hw.unique _ hp₂ _ hq₂ _ h₂ h₄))
  have hc : (∑ p ∈ s ×ˢ s, (F p).card) ≤
      ((range (2*M*X)).filter fun y => n ∈ adj M ε g U y m).card := by
    rw [← card_biUnion hd]
    apply card_le_card
    intro y hy
    obtain ⟨p,hp,hyp⟩ := mem_biUnion.mp hy
    obtain ⟨hy',h₁,h₂,h₃⟩ := mem_filter.mp hyp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hu₁,hg₁⟩ := hg _ ha _ h₁
    obtain ⟨hu₂,hg₂⟩ := hg _ hb _ h₂
    exact mem_filter.mpr ⟨hy',mem_filter.mpr ⟨hn,hu₂,hu₁,by rw [hg₁,hg₂]; exact h₃⟩⟩
  unfold cross
  rw [mul_sum]
  have hb (p : ι × ι) (hp : p ∈ s ×ˢ s) :=
    broaden M X Y m n (I p.1) (I p.2) (m*α p.1-n*α p.2) ε hm hn
      (hw.solid _ (mem_product.mp hp).1) (hw.solid _ (mem_product.mp hp).2)
      (fun x hx => hu (hg _ (mem_product.mp hp).1 x hx).1) hε
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const,nsmul_eq_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · unfold F at hc
    exact_mod_cast hc
  · exact_mod_cast (hw.slice Y m).overlaps (hw.slice Y n)

theorem cross_total (M X Y : ℕ) (s : Finset ι) (I : ι → Finset ℕ) (α : ι → ℝ)
    (U : Finset ℕ) (g : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) (hw : Windows s I)
    (hu : U ⊆ range X) (hg : ∀ j ∈ s, ∀ x ∈ I j, x ∈ U ∧ g x = α j) :
    (M:ℝ)^2 * (∑ m ∈ band M, ∑ n ∈ band M, cross Y s I α m n) ≤
      incidence (2*M*X) M ε g U + 2*s.card*(M:ℝ)^4 * (1+2/ε) := by
  have hi : incidence (2*M*X) M ε g U =
      ∑ m ∈ band M, ∑ n ∈ band M,
        ((range (2*M*X)).filter fun y => n ∈ adj M ε g U y m).card := by
    unfold incidence
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_count _ _ (fun y => adj M ε g U y m)
      (fun _ _ => filter_subset ..)
  simp only [mul_sum,hi,Nat.cast_sum]
  refine (sum_le_sum fun m hm => sum_le_sum fun n hn =>
    cross_bound M X Y m n hm hn s I α U g ε hε hw hu hg).trans ?_
  simp only [sum_add_distrib, sum_const,nsmul_eq_mul,card_band]
  exact le_of_eq (by ring)

end BilateralAnchor.Linear

open Finset
open scoped ComplexConjugate

namespace BilateralAnchor.Linear

theorem choose_phase (z : ℂ) : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ u*z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · exact ⟨0,by simp,by simp [h]⟩
  refine ⟨(‖z‖:ℂ)/z,?_,div_mul_cancel₀ _ h⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

variable {κ : Type*}

theorem gram_bound (s : Finset κ) (Y : ℕ) (F : κ → ℕ → ℂ) :
    (∑ l ∈ range Y, ‖∑ i ∈ s, F i l‖^2) ≤
      ∑ i ∈ s, ∑ j ∈ s, ‖∑ l ∈ range Y, F i l * conj (F j l)‖ := by
  have he : ((∑ l ∈ range Y, ‖∑ i ∈ s, F i l‖^2 : ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ range Y, F i l * conj (F j l) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj',
      map_sum, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ ∑ l ∈ range Y, ‖∑ i ∈ s, F i l‖^2),
    ← Complex.norm_real,he]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)

theorem weighted_gram (s : Finset κ) (Y : ℕ) (F : κ → ℕ → ℂ) (b : ℕ → ℂ)
    (B : ℝ) (hb : ∀ l ∈ range Y, ‖b l‖ ≤ B) :
    ‖∑ l ∈ range Y, b l * (∑ i ∈ s, F i l)‖^2 ≤
      Y*B^2 * ∑ i ∈ s, ∑ j ∈ s, ‖∑ l ∈ range Y, F i l * conj (F j l)‖ := by
  have h₁ : (∑ l ∈ range Y, ‖b l‖^2) ≤ (Y:ℝ)*B^2 := by
    calc
      _ ≤ ∑ _ ∈ range Y, B^2 := sum_le_sum fun l hl => by
        exact pow_le_pow_left₀ (norm_nonneg _) (hb l hl) _
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]
  have h₂ := sum_mul_sq_le_sq_mul_sq (range Y) (fun l => ‖b l‖)
    (fun l => ‖∑ i ∈ s, F i l‖)
  have h₃ := norm_sum_le (range Y) (fun l => b l * ∑ i ∈ s, F i l)
  simp only [norm_mul] at h₃
  exact (pow_le_pow_left₀ (norm_nonneg _) h₃ 2).trans (h₂.trans
    (mul_le_mul h₁ (gram_bound s Y F) (by positivity) (by positivity)))

end BilateralAnchor.Linear

open Finset
open scoped ComplexConjugate

namespace BilateralAnchor.Linear

variable {ι : Type*}

noncomputable def shortPeak (M Y : ℕ) (I : ι → Finset ℕ) (α : ι → ℝ)
    (a b : ℕ → ℂ) (j : ι) : ℂ :=
  ∑ m ∈ band M, ∑ l ∈ slice Y m (I j), a m * b l * wave (l*(m*α j))

private noncomputable def term (_Y : ℕ) (I : ι → Finset ℕ) (α : ι → ℝ)
    (a : ℕ → ℂ) (u : ι → ℂ) (p : ℕ × ι) (l : ℕ) : ℂ :=
  if p.1*l ∈ I p.2 then a p.1 * u p.2 * wave (l*(p.1*α p.2)) else 0

private theorem align (M Y : ℕ) (s : Finset ι) (I : ι → Finset ℕ) (α : ι → ℝ)
    (a b : ℕ → ℂ) (u : ι → ℂ)
    (hu : ∀ j, u j * shortPeak M Y I α a b j = (‖shortPeak M Y I α a b j‖:ℂ)) :
    ((∑ j ∈ s, ‖shortPeak M Y I α a b j‖ : ℝ):ℂ) =
      ∑ l ∈ range Y, b l * (∑ p ∈ band M ×ˢ s, term Y I α a u p l) := by
  simp only [Complex.ofReal_sum, ← hu]
  simp only [shortPeak, slice, sum_filter, mul_sum]
  rw [sum_comm, sum_comm (s := range Y)]
  simp only [sum_product]
  refine sum_congr rfl ?_
  intro m _
  refine sum_congr rfl ?_
  intro j _
  refine sum_congr rfl ?_
  intro l _
  by_cases he : m*l ∈ I j <;> simp only [term,he,ite_true,ite_false] <;> ring

private theorem term_bound (M Y : ℕ) (I : ι → Finset ℕ) (α : ι → ℝ)
    (a : ℕ → ℂ) (u : ι → ℂ) (A : ℝ) (ha : ∀ m ∈ band M, ‖a m‖ ≤ A)
    (hu : ∀ j, ‖u j‖ ≤ 1) (m n : ℕ) (hm : m ∈ band M) (hn : n ∈ band M)
    (j k : ι) :
    ‖∑ l ∈ range Y, term Y I α a u (m,j) l * conj (term Y I α a u (n,k) l)‖ ≤
      A^2 * ‖∑ l ∈ slice Y m (I j) ∩ slice Y n (I k), wave (l*(m*α j-n*α k))‖ := by
  have he : slice Y m (I j) ∩ slice Y n (I k) =
      (range Y).filter fun l => m*l ∈ I j ∧ n*l ∈ I k := by
    ext l
    simp only [slice,mem_inter,mem_filter]
    tauto
  have hf : (∑ l ∈ range Y, term Y I α a u (m,j) l * conj (term Y I α a u (n,k) l)) =
      a m * u j * conj (a n*u k) *
        ∑ l ∈ slice Y m (I j) ∩ slice Y n (I k), wave (l*(m*α j-n*α k)) := by
    rw [he,sum_filter,mul_sum]
    refine sum_congr rfl ?_
    intro l _
    by_cases hx : m*l ∈ I j <;> by_cases hy : n*l ∈ I k <;>
      simp [term,hx,hy,mul_sub,wave_sub]
    ring
  rw [hf,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_mul,norm_mul,RCLike.norm_conj,norm_mul,sq]
  have hz (x : ℕ) (hx : x ∈ band M) (i : ι) : ‖a x‖*‖u i‖ ≤ A :=
    (mul_le_of_le_one_right (norm_nonneg _) (hu i)).trans (ha x hx)
  exact mul_le_mul (hz m hm j) (hz n hn k) (by positivity) ((norm_nonneg _).trans (ha m hm))

theorem peak_cross (M Y : ℕ) (s : Finset ι) (I : ι → Finset ℕ) (α : ι → ℝ)
    (a b : ℕ → ℂ) (A B : ℝ) (ha : ∀ m ∈ band M, ‖a m‖ ≤ A)
    (hb : ∀ l ∈ range Y, ‖b l‖ ≤ B) :
    (∑ j ∈ s, ‖shortPeak M Y I α a b j‖)^2 ≤
      Y*B^2 * (A^2 * ∑ m ∈ band M, ∑ n ∈ band M, cross Y s I α m n) := by
  choose u hu hphase using (fun j => choose_phase (shortPeak M Y I α a b j))
  have hn := congrArg norm (align M Y s I α a b u hphase)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hn
  rw [hn]
  refine (weighted_gram (band M ×ˢ s) Y (term Y I α a u) b B hb).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [sum_product,cross,mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [sum_comm (s := s) (t := band M)]
  exact sum_le_sum fun n hn => sum_le_sum fun j _ => sum_le_sum fun k _ =>
    term_bound M Y I α a u A ha hu m n hm hn j k

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

private theorem concentration (C M X Y L P Z E T : ℝ) (hc : 0 < C) (hm : 0 < M)
    (hx : 0 < X) (_hy : 0 ≤ Y) (hl : 0 ≤ L) (_hp : 0 ≤ P) (hz : 0 ≤ Z)
    (he : 0 < E) (he' : E ≤ 1) (hs : 32*C^8*M*L ≤ C*X*E)
    (hY : Y*M ≤ C*X) (hP : X ≤ C*P) (hZ : P^2 ≤ Y*C^2*(C^2*Z))
    (hT : M^2*Z ≤ T + 2*L*M^4*(1+2/E)) :
    2*M*X*M^2 ≤ 4*C^7*T := by
  have h₁ : X*M^3 ≤ C^7*(M^2*Z) := by
    apply le_of_mul_le_mul_left _ hx
    calc
      _ = X^2*M^3 := by ring
      _ ≤ (C*P)^2*M^3 := by gcongr
      _ = C^2 * M^3 * P^2 := by ring
      _ ≤ C^2 * M^3 * (Y*C^2*(C^2*Z)) := by gcongr
      _ = C^6 * M^2 * Z * (Y*M) := by ring
      _ ≤ C^6 * M^2 * Z * (C*X) := by gcongr
      _ = _ := by ring
  have h₂ : C^7*(2*L*M^4*(1+2/E)) ≤ X*M^3/2 := by
    have h₀ : 1+2/E ≤ 3/E := by
      field_simp
      linarith
    calc
      _ ≤ C^7*(2*L*M^4*(3/E)) := by gcongr
      _ = (32*C^8*M*L)*M^3 * 3/(16*C*E) := by field_simp; ring
      _ ≤ (C*X*E)*M^3 * 3/(16*C*E) := by gcongr
      _ = X*M^3*(3/16) := by field_simp
      _ ≤ _ := by linarith only [show 0 < X*M^3 by positivity]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hT (show 0 ≤ C^7 by positivity)]

noncomputable def radius (C M H : ℕ) : ℝ := 32*(C:ℝ)^8*M/H

def initial (C : ℕ) := 4*C^7

variable {ι : Type*}

theorem peak_incidence (C M X Y H : ℕ) (s : Finset ι) (I : ι → Finset ℕ)
    (α : ι → ℝ) (a b : ℕ → ℂ) (g : ℕ → ℝ) (U : Finset ℕ)
    (hc : 0 < C) (hm : 0 < M) (hx : 0 < X) (hh : 0 < H)
    (he : radius C M H ≤ 1) (hs : s.card*H ≤ C*X) (hy : Y*M ≤ C*X)
    (hw : Windows s I) (hu : U ⊆ range X)
    (hg : ∀ j ∈ s, ∀ x ∈ I j, x ∈ U ∧ g x = α j)
    (ha : ∀ m ∈ band M, ‖a m‖ ≤ C) (hb : ∀ l ∈ range Y, ‖b l‖ ≤ C)
    (hp : (X:ℝ) ≤ C * ∑ j ∈ s, ‖shortPeak M Y I α a b j‖) :
    2*M*X*M^2 ≤ initial C * incidence (2*M*X) M (radius C M H) g U := by
  have he' : 0 < radius C M H := by unfold radius; positivity
  have h₁ := peak_cross M Y s I α a b C C ha hb
  have h₂ := cross_total M X Y s I α U g (radius C M H) he' hw hu hg
  have h₃ : 32*(C:ℝ)^8*M*s.card ≤ C*X*radius C M H := by
    have h₀ : (s.card:ℝ)*H ≤ C*X := by exact_mod_cast hs
    unfold radius
    field_simp
    linarith only [h₀]
  have h := concentration C M X Y s.card (∑ j ∈ s, ‖shortPeak M Y I α a b j‖)
    (∑ m ∈ band M, ∑ n ∈ band M, cross Y s I α m n)
    (radius C M H) _ (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by unfold cross; positivity) he' he h₃ (by exact_mod_cast hy) hp h₁ h₂
  unfold initial
  exact_mod_cast h

end BilateralAnchor.Linear
