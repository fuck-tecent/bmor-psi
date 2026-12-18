import Conjectures.Erdos.P82.Part010

section SourceParityCount
namespace Bounty.Regular82
namespace Parity
open scoped Classical
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Parts (n : I → ℕ) := ∀ i, Fin (n i + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Slices (n : I → ℕ) := ∀ i, Finset (Fin (n i))
variable {n : I → ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def partition (n : I → ℕ) : Finset (Pos n) ≃ Slices n where
  toFun S i := univ.filter fun j => (⟨i,j⟩ : Pos n) ∈ S
  invFun T := univ.filter fun j => j.2 ∈ T j.1
  left_inv S := by ext ⟨i,j⟩; simp
  right_inv T := by funext i; ext j; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_partition (S : Finset (Pos n)) (i : I) (j : Fin (n i)) :
    j ∈ partition n S i ↔ (⟨i,j⟩ : Pos n) ∈ S := by simp [partition]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem partition_compl (S : Finset (Pos n)) (i : I) :
    partition n Sᶜ i = (partition n S i)ᶜ := by ext j; simp [mem_partition]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sizes (T : Slices n) : Parts n := fun i =>
  ⟨(T i).card, Nat.lt_succ_of_le (by simpa using (T i).card_le_univ)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fstLen (t : Parts n) (i : I) : ℕ := t i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sndLen (t : Parts n) (i : I) : ℕ := n i - t i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lengths (S : Finset (Pos n)) := fstLen (sizes (partition n S))
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add_len (t : Parts n) (i : I) : fstLen t i + sndLen t i = n i :=
  Nat.add_sub_of_le (Nat.le_of_lt_succ (t i).isLt)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lengths_compl (S : Finset (Pos n)) :
    lengths Sᶜ = sndLen (sizes (partition n S)) := by
  funext i
  change (partition n Sᶜ i).card = n i - (partition n S i).card
  rw [partition_compl, card_compl, Fintype.card_fin]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def restricted (S : Finset (Pos n)) : Pos (lengths S) ≃ ↥S :=
  let e : ∀ i, Fin (lengths S i) ≃ ↥(partition n S i) :=
    fun i => (Fintype.equivFinOfCardEq (Fintype.card_coe (partition n S i))).symm
  { toFun := fun j => ⟨⟨j.1, e j.1 j.2⟩,
      (mem_partition S _ _).mp (e j.1 j.2).property⟩
    invFun := fun j => ⟨j.val.1, (e j.val.1).symm
      ⟨j.val.2, (mem_partition S _ _).mpr j.property⟩⟩
    left_inv := by rintro ⟨i,j⟩; simp
    right_inv := by rintro ⟨⟨i,j⟩, h⟩; simp }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_class (S : Finset (Pos n)) (j : Pos (lengths S)) :
    (restricted S j).val.1 = j.1 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_prod (S : Finset (Pos n)) (f : Pos n → ℝ) :
    (∏ j : Pos (lengths S), f (restricted S j).val) = ∏ j ∈ S, f j := by
  rw [(restricted S).prod_comp (fun j : S => f j.val), prod_coe_sort]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber (t : Parts n) :
    (univ.filter fun T : Slices n => sizes T = t) =
      Fintype.piFinset (fun i => powersetCard (t i) (univ : Finset (Fin (n i)))) := by
  ext T
  simp [Fintype.mem_piFinset, mem_powersetCard, funext_iff, Fin.ext_iff, sizes]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def multiplicity (t : Parts n) : ℝ := ∏ i, ((n i).choose (t i) : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_cuts (n : I → ℕ) (f : (I → ℕ) → (I → ℕ) → ℝ) :
    (∑ S : Finset (Pos n), f (lengths S) (lengths Sᶜ)) =
      ∑ t : Parts n, multiplicity t * f (fstLen t) (sndLen t) := by
  simp_rw [lengths_compl]
  change (∑ S : Finset (Pos n), (fun T : Slices n => f (fstLen (sizes T))
    (sndLen (sizes T))) (partition n S)) = _
  rw [(partition n).sum_comp (fun T => f (fstLen (sizes T)) (sndLen (sizes T))),
    ← sum_fiberwise' univ (sizes (n := n))
    (fun t => f (fstLen t) (sndLen t))]
  refine sum_congr rfl fun t _ => ?_
  rw [fiber, sum_const, nsmul_eq_mul, Fintype.card_piFinset]
  simp [multiplicity, card_powersetCard]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def joinParts (p : (I → ℕ) × (I → ℕ)) : Σ n : I → ℕ, Parts n :=
  ⟨p.1 + p.2, fun i => ⟨p.1 i, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def splitParts : (Σ n : I → ℕ, Parts n) ≃ (I → ℕ) × (I → ℕ) where
  toFun p := (fstLen p.2, sndLen p.2)
  invFun := joinParts
  left_inv := by
    rintro ⟨n,t⟩
    have he : fstLen t + sndLen t = n := funext (add_len t)
    simp only [joinParts]
    apply Sigma.ext he
    exact Function.hfunext (by rfl) (fun i j hij => by
      obtain rfl := eq_of_heq hij
      exact (Fin.heq_ext_iff (congrArg (fun a : I → ℕ => a i + 1) he)).mpr rfl)
  right_inv := by rintro ⟨s,u⟩; simp [joinParts, fstLen, sndLen, funext_iff]
end
end Parity
end Bounty.Regular82
end SourceParityCount
section SourceParityCut
namespace Bounty.Regular82
namespace Parity
open scoped Classical
open Finset
noncomputable section
variable {V P H : Type*} (G : SimpleGraph V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sign (x y : V) : ℝ := if G.Adj x y then -1 else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_symm (x y : V) : sign G x y = sign G y x := by
  simp only [sign, G.adj_comm (u := x) (v := y)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_abs (x y : V) : |sign G x y| = 1 := by
  unfold sign
  split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_pair (x y : V) : sign G x y * sign G y x = 1 := by
  rw [sign_symm G y x]
  unfold sign
  split <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem internal_edges (X : P → V) (S : Finset P) :
    (∏ i ∈ S, ∏ j ∈ S, sign G (X i) (X j)) = 1 := by
  rw [← prod_product' S S (fun i j => sign G (X i) (X j))]
  refine prod_involution (fun a _ => a.swap) ?_ ?_ ?_ ?_
  · exact fun a _ => sign_pair G _ _
  · rintro ⟨a,b⟩ _ hn he
    change (b,a) = (a,b) at he
    obtain rfl : a = b := (Prod.mk.inj he).2
    exact hn (by simp [sign])
  · intro a ha
    exact mem_product.mpr (mem_product.mp ha).symm
  · intro a _
    rfl
variable [Fintype P]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_sign (X : P → V) (i : P) :
    (∏ j, sign G (X i) (X j)) = (-1 : ℝ) ^ deg G X i := by
  unfold deg sign
  rw [← prod_const, prod_filter]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem parity_indicator (X : P → V) :
    (∏ i, ((∏ j, sign G (X i) (X j)) + 1)) =
      if ok G X then (2:ℝ) ^ Fintype.card P else 0 := by
  simp_rw [degree_sign, neg_one_pow_eq_ite]
  split
  · rename_i h
    simp [show ∀ i, Even (deg G X i) from h, one_add_one_eq_two]
  · rename_i h
    unfold ok at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    apply prod_eq_zero (mem_univ i)
    simp [Nat.not_even_iff_odd.mpr hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def poly (φ : V → ℝ) (X : P → V) : ℝ :=
  ∏ i, ((∏ j, sign G (X i) (X j)) * φ (X i) + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cut (φ : V → ℝ) (X : P → V) (S : Finset P) : ℝ :=
  ∏ i ∈ S, (∏ j ∈ Sᶜ, sign G (X i) (X j)) * φ (X i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expand (φ : V → ℝ) (X : P → V) :
    poly G φ X = ∑ S : Finset P, cut G φ X S := by
  unfold poly cut
  rw [Fintype.prod_add (fun i => (∏ j, sign G (X i) (X j)) * φ (X i)) (fun _ => 1)]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_const_one, mul_one]
  simp_rw [← prod_mul_prod_compl S (fun j => sign G _ (X j)), mul_assoc]
  rw [prod_mul_distrib, internal_edges, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem even_expansion (X : P → V) :
    (if ok G X then (2:ℝ)^Fintype.card P else 0) =
      ∑ S : Finset P, cut G (fun _ => 1) X S := by
  rw [← expand, ← parity_indicator]
  simp [poly]
variable [Fintype H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def field (Y : H → V) (x : V) : ℝ := ∏ h, sign G x (Y h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem field_abs (Y : H → V) (x : V) : |field G Y x| = 1 := by
  simp [field, abs_prod, sign_abs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_indicator (X : P → V) (Y : H → V) :
    poly G (field G Y) X =
      if ∀ i, Even (deg G (Sum.elim X Y) (Sum.inl i)) then
        (2:ℝ)^Fintype.card P else 0 := by
  have hs (i : P) : (∏ j, sign G (X i) (X j)) * field G Y (X i) =
      (-1:ℝ) ^ deg G (Sum.elim X Y) (.inl i) := by
    rw [← degree_sign, Fintype.prod_sum_type]
    rfl
  unfold poly
  simp_rw [hs, neg_one_pow_eq_ite]
  split
  · rename_i h
    simp [h, one_add_one_eq_two]
  · rename_i h
    push Not at h
    obtain ⟨i,hi⟩ := h
    apply prod_eq_zero (mem_univ i)
    simp [Nat.not_even_iff_odd.mpr hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem drop_marks (X : P → V) (Y : H → V) :
    (if ok G (Sum.elim X Y) then (2:ℝ)^Fintype.card (P ⊕ H) else 0) ≤
      (2:ℝ)^Fintype.card H * poly G (field G Y) X := by
  rw [marked_indicator]
  by_cases h : ok G (Sum.elim X Y)
  · rw [ite_eq_left h, ite_eq_left (show ∀ i, Even (deg G (Sum.elim X Y) (.inl i))
      from fun i => h _), Fintype.card_sum, pow_add, mul_comm]
  · rw [ite_eq_right h]
    split <;> positivity
end
end Parity
end Bounty.Regular82
end SourceParityCut
section SourceParityMoment
namespace Bounty.Regular82
namespace Parity
open scoped Classical
open Finset
noncomputable section
variable {I V : Type*} [Fintype I] [Fintype V]
variable (μ : I → V → ℝ) (G : SimpleGraph V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def prob (s : I → ℕ) (X : Pos s → V) : ℝ := ∏ j, μ j.1 (X j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def response {s : I → ℕ} (X : Pos s → V) (i : I) : ℝ :=
  ∑ y, μ i y * ∏ j, sign G (X j) y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def moment (φ : V → ℝ) (s u : I → ℕ) : ℝ :=
  ∑ X : Pos s → V, prob μ s X * (∏ j, φ (X j)) * ∏ i, response μ G X i ^ u i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def major (s u : I → ℕ) : ℝ :=
  ∑ X : Pos s → V, prob μ s X * ∏ i, |response μ G X i| ^ u i
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_nonneg (hμ : ∀ i x, 0 ≤ μ i x) {s : I → ℕ} (X : Pos s → V) :
    0 ≤ prob μ s X := prod_nonneg (fun _ _ => hμ _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem response_le (hμ : ∀ i x, 0 ≤ μ i x) (h1 : ∀ i, ∑ x, μ i x = 1)
    {s : I → ℕ} (X : Pos s → V) (i : I) : |response μ G X i| ≤ 1 := by
  unfold response
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_mul, abs_prod, sign_abs, abs_of_nonneg (hμ _ _), h1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem major_nonneg (hμ : ∀ i x, 0 ≤ μ i x) (s u : I → ℕ) : 0 ≤ major μ G s u :=
  sum_nonneg (fun _ _ => mul_nonneg (prob_nonneg μ hμ _)
    (prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem major_le (hμ : ∀ i x, 0 ≤ μ i x) (h1 : ∀ i, ∑ x, μ i x = 1)
    (s u : I → ℕ) : major μ G s u ≤ 1 := by
  refine le_trans ?_ (prob_sum μ h1 s).le
  apply sum_le_sum
  intro X _
  exact mul_le_of_le_one_right (prob_nonneg μ hμ X) (prod_le_one₀
    (fun i _ => pow_nonneg (abs_nonneg _) _)
    (fun i _ => pow_le_one₀ (abs_nonneg _) (response_le μ G hμ h1 X i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem moment_le (hμ : ∀ i x, 0 ≤ μ i x) {φ : V → ℝ} (hφ : ∀ x, |φ x| ≤ 1)
    (s u : I → ℕ) : |moment μ G φ s u| ≤ major μ G s u := by
  unfold moment major
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro X _
  simp only [abs_mul, abs_prod, abs_pow, abs_of_nonneg (prob_nonneg μ hμ X)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (prob_nonneg μ hμ X)
      (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hφ (X j))))
    (prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integrate (s u : I → ℕ) (X : Pos s → V) :
    (∏ i, response μ G X i ^ u i) =
      ∑ Y : Pos u → V, prob μ u Y * ∏ j, ∏ k, sign G (X j) (Y k) := by
  calc
    _ = ∏ k : Pos u, response μ G X k.1 := by simp [Pos, Fintype.prod_sigma]
    _ = _ := by
      unfold response
      rw [Fintype.prod_sum (fun k : Pos u => fun y : V => μ k.1 y * ∏ j, sign G (X j) y)]
      apply sum_congr rfl
      intro Y _
      rw [prod_mul_distrib, prod_comm (f := fun k j => sign G (X j) (Y k))]
      rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem moment_double (φ : V → ℝ) (s u : I → ℕ) :
    moment μ G φ s u = ∑ X : Pos s → V, ∑ Y : Pos u → V,
      prob μ s X * (∏ j, φ (X j)) * (prob μ u Y * ∏ j, ∏ k, sign G (X j) (Y k)) := by
  simp_rw [moment, integrate μ G s u, mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transpose (s u : I → ℕ) :
    moment μ G (fun _ => 1) s u = moment μ G (fun _ => 1) u s := by
  rw [moment_double, moment_double, sum_comm]
  refine sum_congr rfl fun Y _ => sum_congr rfl fun X _ => ?_
  rw [prod_comm (f := fun j k => sign G (X j) (Y k))]
  simp_rw [sign_symm G (X _) (Y _)]
  simp only [prod_const_one, mul_one]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def twice (u : I → ℕ) (i : I) : ℕ := 2*u i
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem twice_injective : Function.Injective (twice (I := I)) := by
  intro a b h
  funext i
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (congrFun h i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem even_major (s u : I → ℕ) :
    major μ G s (twice u) = moment μ G (fun _ => 1) s (twice u) := by
  simp [major, moment, twice, pow_mul, sq_abs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem even_first_nonneg (hμ : ∀ i x, 0 ≤ μ i x) (s u : I → ℕ) :
    0 ≤ moment μ G (fun _ => 1) (twice s) u := by
  rw [transpose, ← even_major]
  exact major_nonneg μ G hμ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem empty_major (h1 : ∀ i, ∑ x, μ i x = 1) (u : I → ℕ) :
    major μ G 0 u = 1 := by
  have : IsEmpty (Pos (0 : I → ℕ)) := ⟨fun j => Nat.not_lt_zero _ j.2.isLt⟩
  simp [major, response, h1, prob]
end
end Parity
end Bounty.Regular82
end SourceParityMoment
section SourceParityFinite
namespace Bounty.Regular82
namespace Parity
open Finset
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Fintype V] {n : I → ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def splitPositions (S : Finset (Pos n)) :
    (Pos (lengths S) ⊕ Pos (lengths Sᶜ)) ≃ Pos n :=
  (Equiv.sumCongr (restricted S) ((restricted Sᶜ).trans
    (Equiv.subtypeEquivRight (p := fun i => i ∈ Sᶜ) (q := fun i => i ∉ S)
      (fun _ => mem_compl)))).trans (Equiv.sumCompl (fun i => i ∈ S))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def splitSample (S : Finset (Pos n)) :
    (Pos n → V) ≃ ((Pos (lengths S) → V) × (Pos (lengths Sᶜ) → V)) :=
  ((splitPositions S).symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def restrictSample (S : Finset (Pos n)) (X : Pos n → V) (j : Pos (lengths S)) : V :=
  X (restricted S j).val
variable (μ : I → V → ℝ) (G : SimpleGraph V)
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_prob (S : Finset (Pos n)) (X : Pos n → V) :
    prob μ (lengths S) (restrictSample S X) = ∏ j ∈ S, μ j.1 (X j) := by
  exact restricted_prod S (fun j => μ j.1 (X j))
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_cut (S : Finset (Pos n)) (X : Pos n → V) (φ : V → ℝ) :
    cut G φ X S = (∏ j, φ (restrictSample S X j)) *
      ∏ j, ∏ k, sign G (restrictSample S X j) (restrictSample Sᶜ X k) := by
  unfold cut restrictSample
  rw [show (fun a b : Pos n => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (Pos n)) from Subsingleton.elim _ _]
  rw [prod_mul_distrib, mul_comm, restricted_prod S (fun j => φ (X j))]
  apply congrArg (fun z : ℝ => (∏ j ∈ S, φ (X j)) * z)
  refine (restricted_prod S (fun j => ∏ k ∈ Sᶜ, sign G (X j) (X k))).symm.trans ?_
  exact prod_congr rfl fun j _ =>
    (restricted_prod Sᶜ (fun k => sign G (X (restricted S j).val) (X k))).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cut_moment (φ : V → ℝ) (S : Finset (Pos n)) :
    (∑ X : Pos n → V, prob μ n X * cut G φ X S) =
      moment μ G φ (lengths S) (lengths Sᶜ) := by
  rw [moment_double, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (splitSample S) _ _ fun X => ?_
  change _ = prob μ (lengths S) (restrictSample S X) *
    (∏ j, φ (restrictSample S X j)) * (prob μ (lengths Sᶜ) (restrictSample Sᶜ X) *
      ∏ j, ∏ k, sign G (restrictSample S X j) (restrictSample Sᶜ X k))
  rw [restricted_prob, restricted_prob, restricted_cut, prob,
    ← prod_mul_prod_compl S (fun j => μ j.1 (X j))]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sample_moment (φ : V → ℝ) (n : I → ℕ) :
    (∑ X : Pos n → V, prob μ n X * poly G φ X) =
      ∑ t : Parts n, multiplicity t * moment μ G φ (fstLen t) (sndLen t) := by
  simp_rw [expand, mul_sum]
  rw [sum_comm, ← count_cuts n (moment μ G φ)]
  exact sum_congr rfl (fun S _ => cut_moment μ G φ S)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def envelope (n : I → ℕ) : ℝ :=
  ∑ t : Parts n, multiplicity t * major μ G (fstLen t) (sndLen t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem envelope_nonneg (hμ : ∀ i x, 0 ≤ μ i x) (n : I → ℕ) : 0 ≤ envelope μ G n :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _)
    (major_nonneg μ G hμ _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sample_major (hμ : ∀ i x, 0 ≤ μ i x) {φ : V → ℝ} (hφ : ∀ x, |φ x| ≤ 1)
    (n : I → ℕ) : (∑ X : Pos n → V, prob μ n X * poly G φ X) ≤ envelope μ G n := by
  rw [sample_moment]
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (moment_le μ G hμ hφ _ _)) (prod_nonneg fun _ _ => Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sample_even (w : ℕ → ℝ) (n : I → ℕ) :
    (∑ X : Pos n → V, if ok G X then mass w μ n X else 0) =
      (∏ i, w (n i)) * ∑ t : Parts n,
        multiplicity t * moment μ G (fun _ => 1) (fstLen t) (sndLen t) := by
  rw [← sample_moment, mul_sum]
  refine sum_congr rfl fun X _ => ?_
  have hp : poly G (fun _ => 1) X =
      if ok G X then (2:ℝ)^(∑ i, n i) else 0 := by
    rw [expand, ← even_expansion, pos_card]
  rw [hp, mass, prob]
  split <;> ring
end
end Parity
end Bounty.Regular82
end SourceParityFinite
section SourceParityMarks
namespace Bounty.Regular82
namespace Parity
open Series Finset
open scoped Classical
noncomputable section
variable {M α : ℝ} {I : Type*} [Fintype I] {n : I → ℕ} {h : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def price (M α : ℝ) : ℝ := (M+1) * Real.exp (2*α)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem price_pos (hM : 0 < M) (α : ℝ) : 0 < price M α := by
  unfold price
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem w_remove (hM : 0 < M) (hα : 1 ≤ α) (n : ℕ) :
    ((n+1:ℕ) : ℝ) * w M α (n+1) ≤ price M α * w M α n := by
  have ha : 0 < α := by linarith
  have hi : ((n+1:ℕ):ℝ) ≤ (M+1) * Real.exp (α * (2*n+1) / M) := by
    have hl : ((n+1:ℕ):ℝ) / M ≤ α * (2*n+1) / M := by
      apply div_le_div_of_nonneg_right _ hM.le
      push_cast
      nlinarith
    have hd : ((n+1:ℕ):ℝ) / M ≤ Real.exp (α * (2*n+1) / M) :=
      hl.trans (by linarith [Real.add_one_le_exp (α * (2*n+1) / M)])
    rw [div_le_iff₀ hM, mul_comm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_right hi (w_pos _ _ _).le).trans_eq ?_
  unfold price w
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  push_cast
  field_simp
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem w_remove_many (hM : 0 < M) (hα : 1 ≤ α) {n h : ℕ} (hk : h ≤ n) :
    (n.descFactorial h : ℝ) * w M α n ≤ price M α ^ h * w M α (n-h) := by
  induction h generalizing n with
  | zero => simp
  | succ k ih =>
    obtain _ | n := n
    · omega
    have h' := ih (show k ≤ n by omega)
    rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.succ_sub_succ_eq_sub, pow_succ']
    calc
      _ = (n.descFactorial k : ℝ) * (((n+1:ℕ):ℝ) * w M α (n+1)) := by ring
      _ ≤ (n.descFactorial k : ℝ) * (price M α * w M α n) :=
        mul_le_mul_of_nonneg_left (w_remove hM hα n) (Nat.cast_nonneg _)
      _ = price M α * ((n.descFactorial k : ℝ) * w M α n) := by ring
      _ ≤ _ := by rw [mul_assoc (price M α) (price M α ^ k)]; exact
        mul_le_mul_of_nonneg_left h' (price_pos hM _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def classes (j : Fin h ↪ Pos n) (a : Fin h) := (j a).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def markCount (f : Fin h → I) (i : I) : ℕ := Fintype.card {a // f a = i}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_markCount (f : Fin h → I) : ∑ i, markCount f i = h := by
  rw [show (∑ i, markCount f i) = Fintype.card (Σ i, {a // f a = i}) from
    (Fintype.card_sigma).symm, Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_fin]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lengths_eq_filter (S : Finset (Pos n)) (i : I) :
    lengths S i = (S.filter fun j => j.1 = i).card := by
  change (partition n S i).card = _
  refine card_bij (fun k _ => (⟨i,k⟩ : Pos n)) ?_ ?_ ?_
  · exact fun k hk => mem_filter.mpr ⟨(mem_partition S i k).mp hk,rfl⟩
  · intro a _ b _ hab
    simpa using hab
  · rintro ⟨i',k⟩ hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    change i' = i at he
    subst i'
    exact ⟨k, (mem_partition S i k).mpr hj, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lengths_marks (j : Fin h ↪ Pos n) :
    lengths (univ.map j) = markCount (classes j) := by
  funext i
  rw [lengths_eq_filter, filter_map, card_map, markCount, Fintype.card_subtype]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lengths_rest (j : Fin h ↪ Pos n) :
    lengths (univ.map j)ᶜ = n - markCount (classes j) := by
  rw [lengths_compl, ← lengths_marks]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem markCount_le (j : Fin h ↪ Pos n) : markCount (classes j) ≤ n := by
  rw [← lengths_marks]
  exact fun i => Nat.le_of_lt_succ (sizes (partition n (univ.map j)) i).isLt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def markedFiber (n : I → ℕ) (f : Fin h → I) :=
  univ.filter (fun j : Fin h ↪ Pos n => classes j = f)
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sigma_ext {p q : Pos n} (h1 : p.1 = q.1) (h2 : p.2.val = q.2.val) : p = q :=
  Sigma.ext h1 ((Fin.heq_ext_iff (congrArg n h1)).mpr h2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def byClass (f : Fin h → I) (j : ↥(markedFiber n f)) (i : I) :
    {a // f a = i} ↪ Fin (n i) where
  toFun a := ⟨(j.val a.val).2.val, by
    have h1 : (j.val a.val).1 = i :=
      (congrFun (mem_filter.mp j.property).2 a.val).trans a.property
    exact lt_of_lt_of_eq (j.val a.val).2.isLt (congrArg n h1)⟩
  inj' := by
    intro a b hab
    have hj := (mem_filter.mp j.property).2
    apply Subtype.ext
    apply j.val.injective
    apply sigma_ext
    · change classes j.val a.val = classes j.val b.val
      rw [hj, a.property, b.property]
    · exact congrArg Fin.val hab
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem byClass_inj (f : Fin h → I) : Function.Injective (byClass (n := n) f) := by
  intro j k he
  apply Subtype.ext
  ext a : 1
  apply sigma_ext
  · exact congrFun ((mem_filter.mp j.property).2.trans (mem_filter.mp k.property).2.symm) a
  · exact congrArg Fin.val (DFunLike.congr_fun (congrFun he (f a)) ⟨a,rfl⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem markedFiber_card (n : I → ℕ) (f : Fin h → I) :
    (markedFiber n f).card ≤ ∏ i, (n i).descFactorial (markCount f i) := by
  simpa [markCount, Fintype.card_pi] using Fintype.card_le_of_injective _
    (byClass_inj (n := n) f)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pattern_price (hM : 0 < M) (hα : 1 ≤ α) (n : I → ℕ) (f : Fin h → I)
    (hk : markCount f ≤ n) :
    ((markedFiber n f).card:ℝ) * (∏ i, w M α (n i)) ≤
      price M α ^ h * (∏ i, w M α ((n - markCount f) i)) := by
  have hq : ((markedFiber n f).card:ℝ) ≤ ∏ i, ((n i).descFactorial (markCount f i) : ℝ) :=
    by exact_mod_cast markedFiber_card n f
  refine (mul_le_mul_of_nonneg_right hq (prod_nonneg fun _ _ => (w_pos _ _ _).le)).trans ?_
  have he : (∏ i, price M α ^ markCount f i) = price M α ^ h := by
    rw [prod_pow_eq_pow_sum, sum_markCount]
  rw [← prod_mul_distrib, ← he, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (w_pos _ _ _).le)
    (fun i _ => w_remove_many hM hα (hk i))
end
end Parity
end Bounty.Regular82
end SourceParityMarks
section SourceParitySelect
namespace Bounty.Regular82
namespace Parity
open Finset Series
open scoped Classical
noncomputable section
variable {I V P Q : Type} [Fintype I] [Fintype V] [Fintype P] [Fintype Q]
variable {h : ℕ} {n : I → ℕ} {μ : I → V → ℝ} (G : SimpleGraph V)
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ok_comp (e : P ≃ Q) (X : Q → V) (hx : ok G X) : ok G (X ∘ e) := by
  intro i
  have he : (-1:ℝ) ^ deg G (X ∘ e) i = 1 := by
    rw [← degree_sign]
    simp only [Function.comp_apply]
    rw [e.prod_comp (fun j => sign G (X (e i)) (X j)),
      degree_sign, (hx (e i)).neg_one_pow]
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ) ≠ 1)).mp he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev unmarked (j : Fin h ↪ Pos n) : I → ℕ := lengths (univ.map j)ᶜ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def select (j : Fin h ↪ Pos n) : (Pos (unmarked j) ⊕ Fin h) ≃ Pos n :=
  let e : Fin h ≃ ↥(univ.map j) :=
    (Equiv.subtypeUnivEquiv (fun i : Fin h => mem_univ i)).symm.trans
      (Finset.equivMap j univ)
  let e' := (restricted (univ.map j)ᶜ).trans (Equiv.subtypeEquivRight
    (p := fun i => i ∈ (univ.map j)ᶜ) (q := fun i => i ∉ univ.map j) (fun _ => mem_compl))
  (Equiv.sumComm _ _).trans ((Equiv.sumCongr e e').trans (Equiv.sumCompl (· ∈ univ.map j)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def selectLabels (j : Fin h ↪ Pos n) :
    (Pos n → V) ≃ ((Pos (unmarked j) → V) × (Fin h → V)) :=
  ((select j).symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem labels_split (j : Fin h ↪ Pos n) (X : Pos n → V) :
    X ∘ select j = Sum.elim (restrictSample (univ.map j)ᶜ X) (X ∘ j) := by
  funext k
  cases k <;> rfl
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_split (j : Fin h ↪ Pos n) (X : Pos n → V) :
    prob μ n X = prob μ (unmarked j) (restrictSample (univ.map j)ᶜ X) *
      ∏ i, μ (classes j i) (X (j i)) := by
  unfold unmarked
  rw [restricted_prob, prob, ← prod_compl_mul_prod (univ.map j) (fun k => μ k.1 (X k)),
    prod_map]
  rfl
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem drop_at (j : Fin h ↪ Pos n) (X : Pos n → V) :
    (if ok G X then (2:ℝ)^(∑ i, n i) else 0) ≤
      2^h * poly G (field G (X ∘ j)) (restrictSample (univ.map j)ᶜ X) := by
  have ha := drop_marks G (restrictSample (univ.map j)ᶜ X) (X ∘ j)
  rw [← labels_split, Fintype.card_congr (select j), pos_card, Fintype.card_fin] at ha
  refine le_trans ?_ ha
  split
  · rename_i hx
    rw [ite_eq_left (ok_comp G (select j) X hx)]
  · split <;> positivity
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem term_mark (hμ : ∀ i x, 0 ≤ μ i x) (M α : ℝ)
    (j : Fin h ↪ Pos n) (X : Pos n → V) :
    Tilt.term (w M α) G μ n X ≤
      ((∏ i, w M α (n i)) * 2^h * (∏ i, μ (classes j i) (X (j i)))) *
        (prob μ (unmarked j) (restrictSample (univ.map j)ᶜ X) *
          poly G (field G (X ∘ j)) (restrictSample (univ.map j)ᶜ X)) := by
  have hc : 0 ≤ (∏ i, w M α (n i)) * prob μ n X :=
    mul_nonneg (prod_nonneg fun _ _ => (w_pos _ _ _).le) (prob_nonneg μ hμ _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (drop_at G j X) hc).trans_eq ?_)
  · unfold Tilt.term mass prob
    split <;> exact le_of_eq (by ring)
  · rw [prob_split j]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_test (hμ : ∀ i x, 0 ≤ μ i x) (M α : ℝ)
    (j : Fin h ↪ Pos n) (T : (Fin h → V) → Prop) {a : ℝ}
    (hp : (∑ Y, if T Y then ∏ i, μ (classes j i) (Y i) else 0) ≤ a) :
    (∑ X : Pos n → V, if T (X ∘ j) then Tilt.term (w M α) G μ n X else 0) ≤
      (∏ i, w M α (n i)) * 2^h * a * envelope μ G (n - markCount (classes j)) := by
  let c := (∏ i, w M α (n i)) * (2:ℝ)^h
  let b := fun Y : Fin h → V => if T Y then ∏ i, μ (classes j i) (Y i) else 0
  let f := fun (Y : Fin h → V) (X : Pos (unmarked j) → V) =>
    (c * b Y) * (prob μ (unmarked j) X * poly G (field G Y) X)
  have hc : 0 ≤ c := mul_nonneg (prod_nonneg fun _ _ => (w_pos _ _ _).le) (by positivity)
  have hb : ∀ Y, 0 ≤ b Y := by
    intro Y
    unfold b
    split
    · exact prod_nonneg (fun _ _ => hμ _ _)
    · exact le_rfl
  have he : unmarked j = n - markCount (classes j) := lengths_rest _
  calc
    _ ≤ ∑ X : Pos n → V, f (X ∘ j) (restrictSample (univ.map j)ᶜ X) := by
      apply sum_le_sum
      intro X _
      by_cases ht : T (X ∘ j)
      · simp only [f, b, ite_eq_left ht]
        exact term_mark G hμ M α j X
      · simp [ht, f, b]
    _ = ∑ Y, ∑ X, f Y X := by
      rw [sum_comm, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (selectLabels j) _ _ (fun _ => rfl)
    _ ≤ ∑ Y, (c * b Y) * envelope μ G (unmarked j) := by
      refine sum_le_sum fun Y _ => ?_
      unfold f
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sample_major μ G hμ (fun x => (field_abs G Y x).le) _)
        (mul_nonneg hc (hb Y))
    _ = c * (∑ Y, b Y) * envelope μ G (unmarked j) := by rw [← sum_mul, ← mul_sum]
    _ ≤ _ := by
      rw [he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc)
        (envelope_nonneg μ G hμ _)
end
end Parity
end Bounty.Regular82
namespace Bounty.Regular82
namespace Parity
open Finset Series
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V]
variable {μ : I → V → ℝ} (G : SimpleGraph V) {h : ℕ} {M α : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_sum (D : Finset (I → ℕ)) (k : I → ℕ) {f : (I → ℕ) → ℝ} {a : ℝ}
    (hp : ∀ n, 0 ≤ f n) (hs : HasSum f a) :
    (∑ n ∈ D, if k ≤ n then f (n - k) else 0) ≤ a := by
  rw [← sum_filter]
  have hi : Set.InjOn (fun n : I → ℕ => n - k) (↑(D.filter (fun n => k ≤ n))) := by
    intro n hn m hm he
    exact (tsub_add_cancel_of_le (mem_filter.mp hn).2).symm.trans
      ((congrArg (fun z => z + k) he).trans (tsub_add_cancel_of_le (mem_filter.mp hm).2))
  rw [← sum_image hi]
  exact (hs.summable.sum_le_tsum _ (fun n _ => hp n)).trans_eq hs.tsum_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem union_mark (hμ : Tilt.Law μ) (M α : ℝ) (n : I → ℕ) (T : Tilt.Test I V h) :
    (∑ X, if Tilt.stop T n X then Tilt.term (w M α) G μ n X else 0) ≤
      ∑ f : Fin h → I, ∑ j ∈ markedFiber n f,
        ∑ X, if T n j (X ∘ j) then Tilt.term (w M α) G μ n X else 0 := by
  unfold markedFiber
  rw [sum_fiberwise univ classes, sum_comm (s := univ) (t := univ)]
  refine sum_le_sum fun X _ => ?_
  have h0 := Tilt.term_nonneg (G := G) (fun k => (w_pos M α k).le) hμ n X
  have hn : ∀ j ∈ univ, 0 ≤ if T n j (X ∘ j) then Tilt.term (w M α) G μ n X else 0 :=
    fun j _ => by split <;> simp [h0]
  by_cases ht : Tilt.stop T n X
  · rw [ite_eq_left ht]
    obtain ⟨j,hj⟩ := ht
    simpa [hj] using single_le_sum hn (mem_univ j)
  · rw [ite_eq_right ht]
    exact sum_nonneg hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mark_pattern (hμ : Tilt.Law μ) (hM : 0 < M) (hα : 1 ≤ α)
    (n : I → ℕ) (f : Fin h → I) (T : Tilt.Test I V h) {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ j ∈ markedFiber n f,
      (∑ Y, if T n j Y then ∏ i, μ (classes j i) (Y i) else 0) ≤ a) :
    (∑ j ∈ markedFiber n f, ∑ X, if T n j (X ∘ j) then Tilt.term (w M α) G μ n X else 0) ≤
      (2 * price M α)^h * a * (if markCount f ≤ n then
        (∏ i, w M α ((n - markCount f) i)) * envelope μ G (n - markCount f) else 0) := by
  by_cases hk : markCount f ≤ n
  · rw [ite_eq_left hk]
    let q := envelope μ G (n - markCount f)
    calc
      _ ≤ ∑ _j ∈ markedFiber n f, (∏ i, w M α (n i)) * 2^h * a * q := by
        refine sum_le_sum fun j hj => ?_
        have ht := one_test G hμ.nonneg M α j (T n j) (hs j hj)
        rw [(mem_filter.mp hj).2] at ht
        exact ht
      _ = (2:ℝ)^h * a * q * (((markedFiber n f).card : ℝ) * ∏ i, w M α (n i)) := by
        rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ 2^h * a * q * (price M α ^ h * ∏ i, w M α ((n - markCount f) i)) :=
        mul_le_mul_of_nonneg_left (pattern_price hM hα n f hk)
          (mul_nonneg (mul_nonneg (by positivity) ha) (envelope_nonneg μ G hμ.nonneg _))
      _ = _ := by rw [mul_pow]; unfold q; ring
  · have he : markedFiber n f = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hh := markCount_le j
      rw [(mem_filter.mp hj).2] at hh
      exact hk hh
    simp [he, hk]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aggregate (hμ : Tilt.Law μ) (hM : 0 < M) (hα : 1 ≤ α)
    (D : Finset (I → ℕ)) (T : Tilt.Test I V h) (a : (Fin h → I) → ℝ) (ha : ∀ f, 0 ≤ a f)
    (hs : ∀ n ∈ D, ∀ j : Fin h ↪ Pos n,
      (∑ Y, if T n j Y then ∏ i, μ (classes j i) (Y i) else 0) ≤ a (classes j))
    {b : ℝ} (hb : HasSum (fun n : I → ℕ => (∏ i, w M α (n i)) * envelope μ G n) b) :
    Tilt.em (w M α) G D μ (Tilt.stop T) ≤ (2 * price M α)^h * (∑ f, a f) * b := by
  let g := fun n : I → ℕ => (∏ i, w M α (n i)) * envelope μ G n
  have hg : ∀ n, 0 ≤ g n := fun n => mul_nonneg
    (prod_nonneg fun _ _ => (w_pos _ _ _).le) (envelope_nonneg μ G hμ.nonneg n)
  unfold Tilt.em
  calc
    _ ≤ ∑ n ∈ D, ∑ f : Fin h → I, (2 * price M α)^h * a f *
        (if markCount f ≤ n then g (n - markCount f) else 0) := by
      refine sum_le_sum fun n hn => (union_mark G hμ M α n T).trans ?_
      refine sum_le_sum fun f _ => mark_pattern G hμ hM hα n f T (ha f) ?_
      intro j hj
      exact (hs n hn j).trans_eq (congrArg a (mem_filter.mp hj).2)
    _ ≤ ∑ f : Fin h → I, (2 * price M α)^h * a f * b := by
      rw [sum_comm]
      refine sum_le_sum fun f _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (shift_sum D _ hg hb)
        (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (price_pos hM _).le) _) (ha f))
    _ = _ := by rw [← sum_mul, ← mul_sum]
end
end Parity
end Bounty.Regular82
end SourceParitySelect
section SourceSeriesDeriv
namespace Bounty.Regular82.Series
open Set Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coeff (β : ℝ) (j : ℕ) : ℝ := exp (-β * j * ((j : ℝ) - 1) / 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def term (β : ℝ) (j : ℕ) (y : ℝ) : ℝ := coeff β j * (y^j / j.factorial)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def g (β : ℝ) (y : ℝ) : ℝ := ∑' j : ℕ, term β j y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_zero (β : ℝ) : coeff β 0 = 1 := by simp [coeff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_pos (β : ℝ) (j : ℕ) : 0 < coeff β j := exp_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_le_one {β : ℝ} (hβ : 0 ≤ β) (j : ℕ) : coeff β j ≤ 1 := by
  cases j with
  | zero => exact (coeff_zero _).le
  | succ k =>
    unfold coeff
    rw [exp_le_one_iff, Nat.cast_succ, add_sub_cancel_right]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (by positivity))
      (by positivity)) (by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_succ (β : ℝ) (j : ℕ) :
    coeff β (j+1) = coeff β j * exp (-β)^j := by
  unfold coeff
  rw [← exp_nat_mul, ← exp_add, Nat.cast_add, Nat.cast_one]
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem term_norm_bound {β y R : ℝ} (hβ : 0 ≤ β) (hy : |y| ≤ R) (j : ℕ) :
    ‖term β j y‖ ≤ R^j / j.factorial := by
  rw [term, Real.norm_eq_abs, abs_mul, abs_of_pos (coeff_pos _ _), abs_div, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg j.factorial : (0 : ℝ) ≤ _)]
  exact (mul_le_of_le_one_left (by positivity) (coeff_le_one hβ j)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy _) (Nat.cast_nonneg _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem summable_term {β : ℝ} (hβ : 0 ≤ β) (y : ℝ) :
    Summable (fun j => term β j y) :=
  .of_norm_bounded (Real.summable_pow_div_factorial |y|) (term_norm_bound hβ le_rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem g_zero (β : ℝ) : g β 0 = 1 := by
  rw [g, tsum_eq_single 0]
  · simp [term, coeff_zero]
  · intro n hn
    simp [term, zero_pow hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem g_nonneg (β : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ g β y :=
  tsum_nonneg fun j => mul_nonneg (coeff_pos β j).le (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem term_deriv (β : ℝ) (j : ℕ) (y : ℝ) :
    HasDerivAt (term β (j+1)) (term β j (exp (-β) * y)) y := by
  have hd := ((hasDerivAt_pow (j+1) y).div_const (((j+1).factorial : ℕ) : ℝ)).const_mul
    (coeff β (j+1))
  convert! hd using 1
  unfold term
  rw [coeff_succ, Nat.factorial_succ, Nat.cast_mul, mul_pow, Nat.add_sub_cancel]
  have hn : ((j+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem g_deriv {β : ℝ} (hβ : 0 ≤ β) (y : ℝ) :
    HasDerivAt (g β) (g β (exp (-β) * y)) y := by
  let R := |y| + 1
  have hy : y ∈ Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith)
  have hdom : ∀ j z, z ∈ Ioo (-R) R →
      ‖term β j (exp (-β) * z)‖ ≤ (exp (-β) * R)^j / j.factorial := by
    intro j z hz
    apply term_norm_bound hβ
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_lt.mpr hz).le (exp_pos _).le
  have hs : Summable (fun j : ℕ => term β (j+1) y) :=
    (summable_nat_add_iff 1).mpr (summable_term hβ y)
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun j => term β (j+1)) (g' := fun j z => term β j (exp (-β) * z))
    (Real.summable_pow_div_factorial (exp (-β) * R)) isOpen_Ioo isPreconnected_Ioo
    (fun j z _ => term_deriv β j z) hdom hy hs hy
  have ht : g β = fun z => 1 + ∑' j : ℕ, term β (j+1) z := by
    funext z
    rw [g, (summable_term hβ z).tsum_eq_zero_add]
    simp [term, coeff_zero]
  nth_rw 1 [ht]
  exact hd.const_add 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem f_deriv {β : ℝ} (hβ : 0 ≤ β) (y : ℝ) :
    HasDerivAt (fun t => g β (-t)) (-g β (-(exp (-β) * y))) y := by
  simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using
    (g_deriv hβ (-y)).comp y (hasDerivAt_id y).neg
end
end Bounty.Regular82.Series
end SourceSeriesDeriv
section SourceSeriesBarrier
namespace Bounty.Regular82.Series
open Set Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem first_failure {u : ℝ → ℝ} (hc : Continuous u) {a b : ℝ}
    (hs : ∀ t ∈ Icc a b, (∀ x ∈ Ico a t, 0 < u x) → 0 < u t) :
    ∀ t ∈ Icc a b, 0 < u t := by
  intro t ht
  by_contra! h
  obtain ⟨z, ⟨hz, hz'⟩, hmin⟩ :=
    (isCompact_Icc.inter_right (isClosed_le hc continuous_const)).exists_isLeast
      (show (Icc a b ∩ {x | u x ≤ 0}).Nonempty from ⟨t, ht, h⟩)
  refine (not_lt_of_ge hz') (hs z hz ?_)
  intro x hx
  by_contra! hbad
  exact hx.2.not_ge (hmin ⟨⟨hx.1, hx.2.le.trans hz.2⟩, hbad⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem growth_lower {u d : ℝ → ℝ} {a b c : ℝ} (hd : ∀ x, HasDerivAt u (d x) x)
    (hab : a ≤ b) (hh : ∀ x ∈ Ioo a b, c * u x ≤ d x) :
    exp (c * (b - a)) * u a ≤ u b := by
  have hder (x : ℝ) :
      HasDerivAt (fun t => exp (c * (b - t)) * u t)
        (exp (c * (b - x)) * (d x - c * u x)) x := by
    have hh' := ((((hasDerivAt_id' x).const_sub b).const_mul c).exp).mul (hd x)
    convert! hh' using 1
    ring
  have hmon := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (continuous_iff_continuousAt.mpr (fun x => (hder x).continuousAt)).continuousOn
    (fun x _ => (hder x).hasDerivWithinAt) (fun x hx =>
      mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hh x (by rwa [interior_Icc] at hx))))
  simpa using hmon (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem growth_upper {u d : ℝ → ℝ} {a b c : ℝ} (hd : ∀ x, HasDerivAt u (d x) x)
    (hab : a ≤ b) (hh : ∀ x ∈ Ioo a b, d x ≤ c * u x) :
    u b ≤ exp (c * (b - a)) * u a := by
  have h := growth_lower (c := c) (fun x => (hd x).neg) hab (by
    intro x hx
    simpa only [Pi.neg_apply, mul_neg, neg_le_neg_iff] using hh x hx)
  simpa using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_exp {t : ℝ} (ht : t ≤ 1 / 4) : exp t < 2 :=
  (exp_le_exp.mpr ht).trans_lt ((exp_bound_div_one_sub_of_interval
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).trans_lt (by norm_num))
variable {r A : ℝ} {f g₀ : ℝ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_delay (hr : 0 ≤ r) (hr' : r ≤ 1) (hA : (1-r)*A ≤ 1/8)
    (hf : f 0 = 1) (hd : ∀ x, HasDerivAt f (-f (r*x)) x) :
    ∀ t ∈ Icc 0 A, 0 < 2 * f t - f (r*t) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  apply first_failure ((continuous_const.mul hc).sub (hc.comp (continuous_const.mul continuous_id)))
  intro t ht ih
  change 0 < 2 * f t - f (r*t)
  have hlin : ∀ x ∈ Ioo 0 t, (-2) * f x ≤ -f (r*x) := by
    intro x hx
    have hint : 0 < 2 * f x - f (r*x) := ih x ⟨hx.1.le, hx.2⟩
    linarith
  have htpos : 0 < f t := by
    apply lt_of_lt_of_le _ (growth_lower hd ht.1 hlin)
    rw [hf, mul_one]
    exact exp_pos _
  have hrt := mul_nonneg hr ht.1
  have hrt' := mul_le_of_le_one_left ht.1 hr'
  have hrtf := growth_lower (c := -2) hd hrt' (fun x hx =>
    hlin x ⟨hrt.trans_lt hx.1, hx.2⟩)
  have hexp := small_exp (t := 2 * (t - r*t)) (by
    nlinarith [mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hr')])
  have hstep := mul_le_mul_of_nonneg_left hrtf (exp_pos (2 * (t-r*t))).le
  rw [← mul_assoc, ← exp_add, show 2 * (t-r*t) + -2 * (t-r*t) = 0 by ring,
    exp_zero, one_mul] at hstep
  exact sub_pos.mpr (hstep.trans_lt (mul_lt_mul_of_pos_right hexp htpos))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_control (hr : 0 ≤ r) (hr' : r ≤ 1) (hA : (1-r)*A ≤ 1/8)
    (hf : f 0 = 1) (hd : ∀ x, HasDerivAt f (-f (r*x)) x) :
    ∀ t ∈ Icc 0 A, 0 < f t ∧ f t ≤ 1 := by
  have hdelay := short_delay hr hr' hA hf hd
  have hpos : ∀ t ∈ Icc 0 A, 0 < f t := by
    intro t ht
    apply lt_of_lt_of_le _ (growth_lower (c := -2) hd ht.1 ?_)
    · rw [hf, mul_one]
      exact exp_pos _
    · intro x hx
      linarith [hdelay x ⟨hx.1.le, hx.2.le.trans ht.2⟩]
  intro t ht
  refine ⟨hpos t ht, ?_⟩
  have hub := growth_upper (c := 0) hd ht.1 (by
    intro x hx
    have hrx := hpos (r*x) ⟨mul_nonneg hr hx.1.le,
      (mul_le_of_le_one_left hx.1.le hr').trans (hx.2.le.trans ht.2)⟩
    linarith)
  simpa [hf] using hub
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_growth (hr : 0 ≤ r) (hr' : r ≤ 1) (hA : (1-r)*A ≤ 1/8)
    (hg : g₀ 0 = 1) (hpos : ∀ t, 0 ≤ t → 0 ≤ g₀ t)
    (hd : ∀ x, HasDerivAt g₀ (g₀ (r*x)) x) :
    ∀ t ∈ Icc 0 A, exp (t / 2) ≤ g₀ t := by
  have hmon : ∀ a b : ℝ, 0 ≤ a → a ≤ b → g₀ a ≤ g₀ b := by
    intro a b ha hab
    have h := growth_lower (c := 0) hd hab (by
      intro x hx
      rw [zero_mul]
      exact hpos _ (mul_nonneg hr (ha.trans hx.1.le)))
    simpa using h
  intro t ht
  have hl := growth_lower (c := 1/2) hd ht.1 (by
    intro x hx
    have hu := growth_upper (c := 1) hd (mul_le_of_le_one_left hx.1.le hr') (by
      intro y hy
      rw [one_mul]
      have hy₀ := (mul_nonneg hr hx.1.le).trans hy.1.le
      exact hmon _ _ (mul_nonneg hr hy₀) (mul_le_of_le_one_left hy₀ hr'))
    have hexp := small_exp (t := 1 * (x-r*x)) (by
      nlinarith [mul_le_mul_of_nonneg_left (hx.2.le.trans ht.2) (sub_nonneg.mpr hr')])
    linarith [mul_le_mul_of_nonneg_right hexp.le (hpos _ (mul_nonneg hr hx.1.le))])
  simpa only [hg, sub_zero, mul_one, show 1 / 2 * t = t / 2 by ring] using hl
end
end Bounty.Regular82.Series
end SourceSeriesBarrier
section SourceSeriesDelay
namespace Bounty.Regular82.Series
open Set Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem propagate_pair {u v : ℝ → ℝ} {r A : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hA : 0 ≤ A)
    (hu : ∀ x, HasDerivAt u (v (r*x)) x) (hv : ∀ x, HasDerivAt v (u (r*x)) x)
    (hstart : ∀ z ∈ Icc (r*A) A, 0 < u z ∧ 0 < v z)
    {y : ℝ} (hy : A ≤ y) : 0 < u y ∧ 0 < v y := by
  have hbase := mul_le_of_le_one_left hA hr'
  have hc : Continuous (fun z => min (u z) (v z)) :=
    (continuous_iff_continuousAt.mpr (fun z => (hu z).continuousAt)).min
      (continuous_iff_continuousAt.mpr (fun z => (hv z).continuousAt))
  apply lt_min_iff.mp
  refine first_failure hc ?_ y ⟨hbase.trans hy, le_rfl⟩
  intro t ht ih
  apply lt_min_iff.mpr
  rcases le_total t A with h | h
  · exact hstart t ⟨ht.1, h⟩
  have hrange : ∀ x ∈ Ioo A t, 0 < u (r*x) ∧ 0 < v (r*x) := by
    intro x hx
    exact lt_min_iff.mp (ih (r*x) ⟨mul_le_mul_of_nonneg_left hx.1.le hr,
      (mul_le_of_le_one_left (hA.trans hx.1.le) hr').trans_lt hx.2⟩)
  obtain ⟨h1, h2⟩ := hstart A ⟨hbase, le_rfl⟩
  exact ⟨(mul_pos (exp_pos _) h1).trans_le (growth_lower (c := 0) hu h (by
      intro x hx
      rw [zero_mul]
      exact (hrange x hx).2.le)),
    (mul_pos (exp_pos _) h2).trans_le (growth_lower (c := 0) hv h (by
      intro x hx
      rw [zero_mul]
      exact (hrange x hx).1.le))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem delay_comparison {f h : ℝ → ℝ} {r A : ℝ}
    (hr : 1 / 2 ≤ r) (hr' : r ≤ 1) (hA : 0 < A) (hsmall : (1-r)*A ≤ 1/8)
    (hf0 : f 0 = 1) (hf : ∀ x, HasDerivAt f (-f (r*x)) x)
    (hh0 : h 0 = 1) (hn : ∀ t, 0 ≤ t → 0 ≤ h t) (hh : ∀ x, HasDerivAt h (h (r*x)) x)
    {y : ℝ} (hy : 0 ≤ y) : -exp (-(A/8)) * h y ≤ f y := by
  have hr0 : 0 ≤ r := by linarith
  have hshort := short_control hr0 hr' hsmall hf0 hf
  rcases le_total y A with hya | hya
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le) (hn _ hy)).trans
      (hshort y ⟨hy, hya⟩).1.le
  let C := exp (-(A/8))
  let u := fun x => C * h x + f x
  let v := fun x => C * h x - f x
  have hu : ∀ x, HasDerivAt u (v (r*x)) x := by
    intro x
    simpa only [u, v, sub_eq_add_neg] using! ((hh x).const_mul C).add (hf x)
  have hv : ∀ x, HasDerivAt v (u (r*x)) x := by
    intro x
    simpa only [u, v, sub_neg_eq_add] using! ((hh x).const_mul C).sub (hf x)
  have hstart : ∀ z ∈ Icc (r*A) A, 0 < u z ∧ 0 < v z := by
    intro z hz
    have hz' : z ∈ Icc 0 A := ⟨(mul_nonneg hr0 hA.le).trans hz.1, hz.2⟩
    have h1 : 1 < C * h z := by
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
        (short_growth hr0 hr' hsmall hh0 hn hh z hz') (exp_pos _).le)
      rw [← exp_add, one_lt_exp_iff]
      nlinarith [hz.1, mul_le_mul_of_nonneg_right hr hA.le]
    obtain ⟨hp, hb⟩ := hshort z hz'
    dsimp only [u, v]
    constructor <;> linarith
  have hu' : 0 < C * h y + f y := (propagate_pair hr0 hr' hA.le hu hv hstart hya).1
  change -C * h y ≤ f y
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem g_comparison {β A y : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2)
    (hA : 0 < A) (hscale : β*A ≤ 1/8) (hy : 0 ≤ y) :
    -exp (-(A/8)) * g β y ≤ g β (-y) := by
  have he := Real.add_one_le_exp (-β)
  have hr : 1/2 ≤ exp (-β) := by linarith
  have hr' := exp_le_one_iff.mpr (neg_nonpos.mpr hβ)
  have hs : (1-exp (-β))*A ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right (by linarith : 1-exp (-β) ≤ β) hA.le).trans hscale
  exact delay_comparison (f := fun t => g β (-t)) hr hr' hA hs
    (by simpa using g_zero β) (f_deriv hβ) (g_zero β) (fun _ ht => g_nonneg β ht)
    (g_deriv hβ) hy
end
end Bounty.Regular82.Series
end SourceSeriesDelay
section SourceSeriesGamma
namespace Bounty.Regular82.Series
open Real Set MeasureTheory
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def gammaDensity (n : ℕ) (t : ℝ) : ℝ := exp (-t) * t^n / n.factorial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gammaDensity_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ gammaDensity n t := by
  unfold gammaDensity
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gammaDensity_integral (n : ℕ) : ∫ t in Ioi 0, gammaDensity n t = 1 := by
  have hm := (Real.Gamma_eq_integral (s := (n : ℝ)+1) (by positivity)).symm
  simp only [add_sub_cancel_right, rpow_natCast, Gamma_nat_eq_factorial] at hm
  unfold gammaDensity
  rw [integral_div, hm, div_self]
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gammaDensity_integrable (n : ℕ) : IntegrableOn (gammaDensity n) (Ioi 0) :=
  Integrable.of_integral_ne_zero (by rw [gammaDensity_integral]; norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_gamma_tsum {a : ℕ → ℝ} (ha : Summable a) (s : ℕ) :
    (∫ t in Ioi 0, ∑' j : ℕ, a j * gammaDensity (s+j) t) = ∑' j : ℕ, a j := by
  let f := fun (j : ℕ) (t : ℝ) => a j * gammaDensity (s+j) t
  have hi : ∀ j, Integrable (f j) (volume.restrict (Ioi 0)) :=
    fun j => (gammaDensity_integrable (s+j)).const_mul (a j)
  have hs : Summable (fun j => ∫ t in Ioi 0, ‖f j t‖) := by
    apply ha.norm.congr
    intro j
    calc
      ‖a j‖ = ∫ t in Ioi 0, ‖a j‖ * gammaDensity (s+j) t := by
        rw [integral_const_mul, gammaDensity_integral, mul_one]
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only [f]
        rw [norm_mul, Real.norm_of_nonneg (gammaDensity_nonneg _ (le_of_lt ht))]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  apply tsum_congr
  intro j
  dsimp only [f]
  rw [integral_const_mul, gammaDensity_integral, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem w_add (M α : ℝ) (s j : ℕ) :
    w M α (s+j) = w M α s * step M α s ^ j * coeff (2*α/M) j := by
  induction j with
  | zero => simp [coeff_zero]
  | succ j ih =>
    rw [w_succ, ih, coeff_succ, pow_succ]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gamma_summand (M α : ℝ) (s j : ℕ) (x t : ℝ) :
    B M α s j * x^j * gammaDensity (s+j) t =
      w M α s * gammaDensity s t * term (2*α/M) j (t * step M α s * x) := by
  have hc : ((s+j).factorial : ℝ) =
      ((s+j).choose s : ℝ) * (s.factorial : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.choose_symm_add]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial s j).symm
  have hpos : 0 < ((s+j).choose s : ℝ) :=
    by exact_mod_cast Nat.choose_pos (Nat.le_add_right s j)
  unfold B gammaDensity term
  rw [w_add, hc, pow_add, mul_pow, mul_pow]
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def integrand (M α : ℝ) (s : ℕ) (x t : ℝ) : ℝ :=
  w M α s * gammaDensity s t * g (2*α/M) (t * step M α s * x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem F_eq_gamma_integral {M α : ℝ} (hM : 0 < M) (hα : 0 < α) (s : ℕ) (x : ℝ) :
    F M α s x = ∫ t in Ioi 0, integrand M α s x t := by
  unfold F
  rw [← integral_gamma_tsum (summable_B_mul_pow hM hα s x) s]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  unfold integrand g
  rw [← tsum_mul_left]
  exact tsum_congr (fun j => gamma_summand M α s j x t)
end
end Bounty.Regular82.Series
end SourceSeriesGamma
section SourceSeriesComparison
namespace Bounty.Regular82.Series
open Set Real MeasureTheory
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem F_pos {M α x : ℝ} (hM : 0 < M) (hα : 0 < α) (s : ℕ) (hx : 0 ≤ x) :
    0 < F M α s x := by
  exact (summable_B_mul_pow hM hα s x).tsum_pos
    (fun j => mul_nonneg (B_pos _ _ _ _).le (pow_nonneg hx _)) 0 (by
      simpa only [pow_zero, mul_one] using B_pos M α s 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem g_abs {β : ℝ} (hβ : 0 ≤ β) (y : ℝ) :
    |g β y| ≤ g β |y| := by
  have h := norm_tsum_le_tsum_norm (summable_term hβ y).norm
  simpa only [g, term, Real.norm_eq_abs, abs_mul, abs_of_pos (coeff_pos _ _),
    abs_div, abs_pow, Nat.abs_cast] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integrand_integrable {M α : ℝ} (hM : 0 < M) (hα : 0 < α) (s : ℕ) (x : ℝ) :
    Integrable (integrand M α s x) (volume.restrict (Ioi 0)) := by
  have hi : Integrable (integrand M α s |x|) (volume.restrict (Ioi 0)) := by
    apply Integrable.of_integral_ne_zero
    rw [← F_eq_gamma_integral hM hα]
    exact (F_pos hM hα s (abs_nonneg x)).ne'
  have hβ : 0 ≤ 2 * α / M := by positivity
  apply hi.mono'
  · have hcg : Continuous (g (2 * α / M)) :=
      continuous_iff_continuousAt.mpr (fun t => (g_deriv hβ t).continuousAt)
    have hc : Continuous (integrand M α s x) := by
      unfold integrand gammaDensity
      exact (show Continuous (fun t : ℝ => w M α s *
        (exp (-t) * t^s / s.factorial)) by fun_prop).mul
          (hcg.comp (show Continuous (fun t => t * step M α s * x) by fun_prop))
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (show MeasurableSet (Ioi (0 : ℝ)) from measurableSet_Ioi)] with t ht
    have hwt := mul_nonneg (w_pos M α s).le (gammaDensity_nonneg s (le_of_lt ht))
    have hy := g_abs hβ (t * step M α s * x)
    rw [abs_mul, abs_of_pos (mul_pos ht (step_pos M α s))] at hy
    unfold integrand
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwt]
    exact mul_le_mul_of_nonneg_left hy hwt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integrand_comparison {M α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hscale : 4 * α ≤ M) (s : ℕ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    -exp (-(M / (128 * α))) * integrand M α s |x| t ≤ integrand M α s x t := by
  have hwt := mul_nonneg (w_pos M α s).le (gammaDensity_nonneg s ht.le)
  have hy := mul_pos ht (step_pos M α s)
  unfold integrand
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hwt
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hg := g_nonneg (2*α/M) (mul_nonneg hy.le hx)
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le) hg).trans hg
  · rw [abs_of_nonpos hx, mul_neg]
    have hβ : 2 * α / M ≤ 1 / 2 := (div_le_iff₀ hM).mpr (by linarith)
    have hA : 0 < M / (16*α) := by positivity
    have hprod : (2*α/M) * (M/(16*α)) = 1/8 := by field_simp; ring
    have h := g_comparison (by positivity) hβ hA hprod.le
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hy.le hx))
    rw [neg_neg, show M / (16 * α) / 8 = M / (128 * α) by ring] at h
    exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem F_comparison {M α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hscale : 4 * α ≤ M) (s : ℕ) (x : ℝ) :
    -exp (-(M / (128 * α))) * F M α s |x| ≤ F M α s x := by
  rw [F_eq_gamma_integral hM hα, F_eq_gamma_integral hM hα, ← integral_const_mul]
  apply integral_mono_ae ((integrand_integrable hM hα s |x|).const_mul _)
    (integrand_integrable hM hα s x)
  filter_upwards [ae_restrict_mem (show MeasurableSet (Ioi (0 : ℝ)) from measurableSet_Ioi)] with t ht
  exact integrand_comparison hM hα hscale s x ht
end
end Bounty.Regular82.Series
end SourceSeriesComparison
section SourceParityCoeff
namespace Bounty.Regular82
namespace Parity
open Series
open scoped Classical
noncomputable section
variable {M α : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_compare (s u : ℕ) :
    (((s+(u+1)).choose s : ℝ))^2 ≤
      2 * ((s+u).choose s : ℝ) * ((s+(u+2)).choose s : ℝ) := by
  have step (j : ℕ) : ((s+j).choose s : ℝ) * (s + (j:ℝ) + 1) =
      ((s+(j+1)).choose s : ℝ) * (j + 1 : ℝ) := by
    have h := Nat.choose_mul_succ_eq (s+j) s
    rw [show s + j + 1 - s = j + 1 by omega] at h
    exact_mod_cast h
  have h1 := step u
  have h2 := step (u+1)
  push_cast at h2
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (u+1:ℝ) * (s + ((u:ℝ)+1) + 1) by positivity)
  calc
    _ = (((s+u).choose s : ℝ) * (s + (u:ℝ) + 1)) *
        (((s+(u+2)).choose s : ℝ) * (u+1+1:ℝ)) := by rw [h1, ← h2]; ring
    _ = (((s+u).choose s : ℝ) * ((s+(u+2)).choose s : ℝ)) *
        ((s + (u:ℝ) + 1) * (u+1+1:ℝ)) := by ring
    _ ≤ (((s+u).choose s : ℝ) * ((s+(u+2)).choose s : ℝ)) *
        (2 * ((u+1:ℝ) * (s + ((u:ℝ)+1) + 1))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [show 0 ≤ (s:ℝ) * (u:ℝ) by positivity]
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem B_compare (hr : Real.exp (2 * α / M) ≤ 2) (s u : ℕ) :
    (B M α s (u+1))^2 ≤ 4 * B M α s u * B M α s (u+2) := by
  have hw : w M α (s+(u+1)) ^ 2 =
      Real.exp (2 * α / M) * (w M α (s+u) * w M α (s+(u+2))) := by
    unfold w
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    push_cast
    congr 1
    ring
  have h0 := w_pos M α (s+u)
  have h2 := w_pos M α (s+(u+2))
  unfold B
  rw [mul_pow, hw]
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_right hr (mul_nonneg h0.le h2.le))
    (choose_compare s u) (sq_nonneg _) (by positivity)).trans_eq ?_
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem odd_bound (hr : Real.exp (2 * α / M) ≤ 2) (s u : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    B M α s (u+1) * x^(u+1) ≤ B M α s u * x^u + B M α s (u+2) * x^(u+2) := by
  have h0 := B_pos M α s u
  have h2 := B_pos M α s (u+2)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ 4 * (B M α s u * x^u) * (B M α s (u+2) * x^(u+2)) := by
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_right (B_compare hr s u)
        (sq_nonneg (x^(u+1)))).trans_eq ?_
      rw [pow_succ, pow_succ, pow_succ]
      ring
    _ ≤ _ := by nlinarith only [sq_nonneg (B M α s u * x^u - B M α s (u+2) * x^(u+2))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Fe (M α : ℝ) (s : ℕ) (x : ℝ) : ℝ :=
  ∑' j, B M α s (2*j) * x^(2*j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Fe_nonneg (M α : ℝ) (s : ℕ) (x : ℝ) : 0 ≤ Fe M α s x := by
  apply tsum_nonneg
  intro j
  rw [pow_mul]
  exact mul_nonneg (B_pos _ _ _ _).le (pow_nonneg (sq_nonneg _) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Fe_abs (M α : ℝ) (s : ℕ) (x : ℝ) : Fe M α s |x| = Fe M α s x := by
  unfold Fe
  simp_rw [pow_mul, sq_abs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem F_nonneg (M α : ℝ) (s : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F M α s x :=
  tsum_nonneg fun _ => mul_nonneg (B_pos _ _ _ _).le (pow_nonneg hx _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem F_abs (hM : 0 < M) (hα : 0 < α) (s : ℕ) (x : ℝ) :
    |F M α s x| ≤ F M α s |x| := by
  have h := norm_tsum_le_tsum_norm (summable_B_mul_pow hM hα s x).norm
  simpa only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (B_pos _ _ _ _), abs_pow] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem F_le_Fe (hM : 0 < M) (hα : 0 < α) (hr : Real.exp (2 * α / M) ≤ 2)
    (s : ℕ) {x : ℝ} (hx : 0 ≤ x) : F M α s x ≤ 3 * Fe M α s x := by
  let f := fun u : ℕ => B M α s u * x^u
  have hf : Summable f := summable_B_mul_pow hM hα s x
  have he : Summable (fun j : ℕ => f (2*j)) := hf.comp_injective (by intro i j h; omega)
  have ho : Summable (fun j : ℕ => f (2*j+1)) := hf.comp_injective (by intro i j h; change 2*i+1=2*j+1 at h; omega)
  have he' : Summable (fun j : ℕ => f (2*(j+1))) :=
    (summable_nat_add_iff (f := fun j => f (2*j)) 1).mpr he
  have h := ho.tsum_le_tsum (fun j => show f (2*j+1) ≤ f (2*j) + f (2*(j+1)) by
    rw [Nat.mul_add, Nat.mul_one]
    exact odd_bound hr s (2*j) hx) (he.add he')
  rw [he.tsum_add he'] at h
  have ht := tsum_eq_zero_add' (f := fun j => f (2*j)) he'
  have hp : 0 ≤ f (2*0) := mul_nonneg (B_pos _ _ _ _).le (pow_nonneg hx _)
  change (∑' j, f j) ≤ 3 * (∑' j, f (2*j))
  rw [← tsum_even_add_odd (f := f) he ho]
  linarith
end
end Parity
end Bounty.Regular82
end SourceParityCoeff
section SourceParityRows
namespace Bounty.Regular82
namespace Parity
open Series Finset
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Fintype V]
variable {M α ε : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wt (M α : ℝ) (s u : I → ℕ) : ℝ := ∏ i, B M α (s i) (u i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wt_pos (M α : ℝ) (s u : I → ℕ) : 0 < wt M α s u :=
  prod_pos fun _ _ => B_pos _ _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wt_symm (M α : ℝ) (s u : I → ℕ) : wt M α s u = wt M α u s :=
  prod_congr rfl fun _ _ => B_symmetric _ _ _ _
variable (μ : I → V → ℝ) (G : SimpleGraph V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def signed (M α : ℝ) (s u : I → ℕ) : ℝ := wt M α s u * moment μ G (fun _ => 1) s u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def positive (M α : ℝ) (s u : I → ℕ) : ℝ := wt M α s u * major μ G s u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signed_symm (M α : ℝ) (s u : I → ℕ) :
    signed μ G M α s u = signed μ G M α u s := by
  rw [signed, signed, transpose, wt_symm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_even (M α : ℝ) (s u : I → ℕ) :
    positive μ G M α s (twice u) = signed μ G M α s (twice u) := by
  rw [positive, signed, even_major]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_nonneg (hμ : ∀ i x, 0 ≤ μ i x) (M α : ℝ) (s u : I → ℕ) :
    0 ≤ positive μ G M α s u :=
  mul_nonneg (wt_pos _ _ _ _).le (major_nonneg μ G hμ s u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signed_abs (hμ : ∀ i x, 0 ≤ μ i x) (M α : ℝ) (s u : I → ℕ) :
    |signed μ G M α s u| ≤ positive μ G M α s u := by
  rw [signed, abs_mul, abs_of_pos (wt_pos _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (moment_le μ G hμ (fun _ => by simp) _ _)
    (wt_pos _ _ _ _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem generate (hM : 0 < M) (hα : 0 < α) (s : I → ℕ)
    (ρ : ℕ → ℕ) (hρ : Function.Injective ρ) (r : (Pos s → V) → I → ℝ) :
    HasSum (fun u : I → ℕ => wt M α s (ρ ∘ u) *
      ∑ X : Pos s → V, prob μ s X * ∏ i, r X i ^ ρ (u i))
      (∑ X : Pos s → V, prob μ s X * ∏ i, ∑' j, B M α (s i) (ρ j) * r X i ^ ρ j) := by
  simp_rw [mul_sum]
  refine hasSum_sum fun X _ => ?_
  have h := independent_series (fun i j => B M α (s i) (ρ j) * r X i ^ ρ j)
    (fun i => (summable_B_mul_pow hM hα (s i) (r X i)).comp_injective hρ)
  refine (h.mul_left (prob μ s X)).congr_fun ?_
  intro u
  rw [prod_mul_distrib, mul_left_comm]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signed_row (hM : 0 < M) (hα : 0 < α) (s : I → ℕ) :
    (∑' u, signed μ G M α s u) =
      ∑ X : Pos s → V, prob μ s X * ∏ i, F M α (s i) (response μ G X i) := by
  simpa only [signed, moment, prod_const_one, mul_one, F, id_eq, Function.id_comp]
    using (generate μ hM hα s id Function.injective_id (response μ G)).tsum_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_row (hM : 0 < M) (hα : 0 < α) (s : I → ℕ) :
    (∑' u, positive μ G M α s u) =
      ∑ X : Pos s → V, prob μ s X * ∏ i, F M α (s i) |response μ G X i| :=
  (generate μ hM hα s id Function.injective_id (fun X i => |response μ G X i|)).tsum_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem even_row (hM : 0 < M) (hα : 0 < α) (s : I → ℕ) :
    (∑' u, signed μ G M α s (twice u)) =
      ∑ X : Pos s → V, prob μ s X * ∏ i, Fe M α (s i) (response μ G X i) := by
  simpa only [signed, moment, prod_const_one, mul_one, Fe, twice, Function.comp_def]
    using! (generate μ hM hα s (fun j => 2*j) (by intro i j h; change 2*i=2*j at h; omega) (response μ G)).tsum_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_compare (hμ : ∀ i x, 0 ≤ μ i x)
    (hM : 0 < M) (hα : 0 < α) (hr : Real.exp (2 * α / M) ≤ 2) (s : I → ℕ) :
    (∑' u, positive μ G M α s u) ≤
      3 ^ Fintype.card I * (∑' u, signed μ G M α s (twice u)) := by
  rw [positive_row μ G hM hα, even_row μ G hM hα, mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (prob_nonneg μ hμ X)
  have h := prod_le_prod₀ (s := univ)
    (fun i _ => F_nonneg M α (s i) (abs_nonneg (response μ G X i)))
    (fun i _ => F_le_Fe hM hα hr (s i) (abs_nonneg (response μ G X i)))
  simpa only [prod_mul_distrib, prod_const, card_univ, Fe_abs] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_floor (f g : I → ℝ) (hε : 0 ≤ ε)
    (h : ∀ i, |f i| ≤ g i) (hl : ∀ i, -ε * g i ≤ f i) :
    -ε * (∏ i, g i) ≤ ∏ i, f i := by
  have hg : ∀ i, 0 ≤ g i := fun i => (abs_nonneg _).trans (h i)
  by_cases hf : ∀ i, 0 ≤ f i
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε)
      (prod_nonneg fun i _ => hg i)) (prod_nonneg fun i _ => hf i)
  push Not at hf
  obtain ⟨i,hi⟩ := hf
  have h' : |f i| ≤ ε * g i := by rw [abs_of_neg hi]; linarith [hl i]
  have hle : |∏ j, f j| ≤ ε * ∏ j, g j := by
    rw [abs_prod, ← mul_prod_erase _ (fun j => |f j|) (mem_univ i),
      ← mul_prod_erase _ g (mem_univ i), ← mul_assoc]
    exact mul_le_mul h' (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => h j))
      (prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg hε (hg i))
  rw [neg_mul]
  exact (abs_le.mp hle).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_floor (hμ : ∀ i x, 0 ≤ μ i x) (hM : 0 < M) (hα : 0 < α) (hε : 0 ≤ ε)
    (hF : ∀ s x, -ε * F M α s |x| ≤ F M α s x) (s : I → ℕ) :
    -ε * (∑' u, positive μ G M α s u) ≤ ∑' u, signed μ G M α s u := by
  rw [positive_row μ G hM hα, signed_row μ G hM hα, mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (product_floor _ _ hε
    (fun i => F_abs hM hα _ _) (fun i => hF _ _)) (prob_nonneg μ hμ X)
end
end Parity
end Bounty.Regular82
end SourceParityRows
section SourceParityCompare
namespace Bounty.Regular82
namespace Parity
open Series Finset
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Fintype V] {M α : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def base (M α : ℝ) (n : I → ℕ) : ℝ := ∏ i, w M α (n i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem base_pos (M α : ℝ) (n : I → ℕ) : 0 < base M α n :=
  prod_pos fun _ _ => w_pos _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wt_parts (M α : ℝ) {n : I → ℕ} (t : Parts n) :
    wt M α (fstLen t) (sndLen t) = base M α n * multiplicity t := by
  unfold wt base multiplicity
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [B, add_len]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wt_sum (M α : ℝ) (n : I → ℕ) :
    (∑' t : Parts n, wt M α (fstLen t) (sndLen t)) =
      base M α n * 2^(∑ i, n i) := by
  rw [tsum_fintype]
  simp_rw [wt_parts, ← mul_sum]
  congr 1
  simpa only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_finset,
    pos_card, Nat.cast_pow, Nat.cast_ofNat] using (count_cuts n (fun _ _ => 1)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wt_summable (hM : 0 < M) (hα : 0 < α) :
    Summable (Function.uncurry (wt (I := I) M α)) := by
  apply (splitParts (I := I)).summable_iff.mp
  apply (summable_sigma_of_nonneg (fun p => (wt_pos M α _ _).le)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  change Summable (fun n : I → ℕ => ∑' t : Parts n, wt M α (fstLen t) (sndLen t))
  simp_rw [wt_sum]
  exact summable_total _ (summable_w_mul_pow hM hα 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regroup (M α : ℝ) (f : (I → ℕ) → (I → ℕ) → ℝ)
    (hf : Summable (Function.uncurry (fun s u => wt M α s u * f s u))) :
    HasSum (fun n : I → ℕ => base M α n * ∑ t : Parts n,
      multiplicity t * f (fstLen t) (sndLen t)) (∑' s, ∑' u, wt M α s u * f s u) := by
  have h := (splitParts (I := I)).hasSum_iff.mpr hf.hasSum
  rw [hf.tsum_prod] at h
  refine h.sigma fun n => ?_
  change HasSum (fun t : Parts n => wt M α (fstLen t) (sndLen t) *
    f (fstLen t) (sndLen t)) _
  simp_rw [wt_parts, mul_assoc, mul_sum]
  exact hasSum_fintype _
variable (μ : I → V → ℝ) (G : SimpleGraph V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_summable (hμ : ∀ i x, 0 ≤ μ i x) (h1 : ∀ i, ∑ x, μ i x = 1)
    (hM : 0 < M) (hα : 0 < α) :
    Summable (Function.uncurry (positive μ G M α)) := by
  refine Summable.of_nonneg_of_le (fun p => positive_nonneg μ G hμ M α p.1 p.2)
    (fun p => ?_) (wt_summable hM hα)
  exact mul_le_of_le_one_right (wt_pos _ _ _ _).le (major_le μ G hμ h1 _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signed_summable (hμ : ∀ i x, 0 ≤ μ i x) (h1 : ∀ i, ∑ x, μ i x = 1)
    (hM : 0 < M) (hα : 0 < α) :
    Summable (Function.uncurry (signed μ G M α)) :=
  Summable.of_norm_bounded (positive_summable μ G hμ h1 hM hα) fun p => by
    rw [Real.norm_eq_abs]
    exact signed_abs μ G hμ M α p.1 p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def A (M α : ℝ) : ℝ := ∑' s, ∑' u, positive μ G M α s u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E (M α : ℝ) : ℝ := ∑' s, ∑' u, signed μ G M α (twice s) (twice u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem envelope_series (hμ : ∀ i x, 0 ≤ μ i x) (h1 : ∀ i, ∑ x, μ i x = 1)
    (hM : 0 < M) (hα : 0 < α) :
    HasSum (fun n : I → ℕ => base M α n * envelope μ G n) (A μ G M α) :=
  regroup M α (major μ G) (positive_summable μ G hμ h1 hM hα)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Z_series (hμ : ∀ i x, 0 ≤ μ i x) (h1 : ∀ i, ∑ x, μ i x = 1)
    (hM : 0 < M) (hα : 0 < α) :
    Z (w M α) μ G = ∑' s, ∑' u, signed μ G M α s u := by
  unfold Z
  simp_rw [sample_even]
  exact (regroup M α (moment μ G (fun _ => 1)) (signed_summable μ G hμ h1 hM hα)).tsum_eq
end
end Parity
end Bounty.Regular82
namespace Bounty.Regular82
namespace Parity
open Series Finset
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Fintype V] {M α : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subseries2 {D : Type*} {f : D → D → ℝ} (hf : Summable (Function.uncurry f))
    {a b : D → D} (ha : Function.Injective a) (hb : Function.Injective b) :
    Summable (Function.uncurry (fun x y => f (a x) (b y))) := by
  have hinj : Function.Injective (fun p : D × D => (a p.1, b p.2)) := by
    intro p q hpq
    exact Prod.ext (ha (congrArg Prod.fst hpq)) (hb (congrArg Prod.snd hpq))
  exact hf.comp_injective hinj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Proof82DoubleSeriesBound {D : Type*} {f g : D → D → ℝ} {a : D → D}
    (hf : Summable (Function.uncurry f)) (hg : Summable (Function.uncurry g))
    (ha : Function.Injective a) {c : ℝ} (hc : 0 ≤ c)
    (hrow : ∀ s, (∑' u, f s u) ≤ c * (∑' u, g s (a u)))
    (hrow2 : ∀ s, (∑' u, g (a s) u) ≤ c * (∑' u, g (a s) (a u)))
    (hsym : ∀ s u, g s u = g u s) :
    (∑' s, ∑' u, f s u) ≤ c * c * (∑' s, ∑' u, g (a s) (a u)) := by
  have hinj : Function.Injective (fun p : D × D => (p.1, a p.2)) := by
    intro p q h
    change (p.1, a p.2) = (q.1, a q.2) at h
    rcases Prod.mk.inj h with ⟨h0, h1⟩
    exact Prod.ext h0 (ha h1)
  have hinj2 : Function.Injective (fun p : D × D => (a p.1, a p.2)) := by
    intro p q h
    change (a p.1, a p.2) = (a q.1, a q.2) at h
    rcases Prod.mk.inj h with ⟨h0, h1⟩
    exact Prod.ext (ha h0) (ha h1)
  have hGa : Summable (Function.uncurry (fun s u => g s (a u))) := hg.comp_injective hinj
  have hGaa : Summable (Function.uncurry (fun s u => g (a s) (a u))) :=
    hg.comp_injective hinj2
  have hAs : Summable (fun s => ∑' u, g (a s) u) := hg.prod.comp_injective ha
  have hfirst : (∑' s, ∑' u, f s u) ≤ c * (∑' s, ∑' u, g s (a u)) := by
    rw [← tsum_mul_left]
    exact hf.prod.tsum_le_tsum hrow (hGa.prod.mul_left c)
  have htranspose : (∑' s, ∑' u, g s (a u)) = (∑' s, ∑' u, g (a s) u) := by
    refine hGa.tsum_comm.symm.trans ?_
    exact tsum_congr fun s => tsum_congr fun u => hsym u (a s)
  have hsecond : (∑' s, ∑' u, g (a s) u) ≤ c * (∑' s, ∑' u, g (a s) (a u)) := by
    rw [← tsum_mul_left]
    exact hAs.tsum_le_tsum hrow2 (hGaa.prod.mul_left c)
  rw [htranspose] at hfirst
  calc
    _ ≤ c * (∑' s, ∑' u, g (a s) u) := hfirst
    _ ≤ c * (c * (∑' s, ∑' u, g (a s) (a u))) :=
      mul_le_mul_of_nonneg_left hsecond hc
    _ = _ := by rw [mul_assoc]


variable (μ : I → V → ℝ) (G : SimpleGraph V)
variable (hμ : ∀ i x, 0 ≤ μ i x) (h1 : ∀ i, ∑ x, μ i x = 1)
variable (hM : 0 < M) (hα : 0 < α)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem even_nonneg (hp : ∀ i x, 0 ≤ μ i x) (M α : ℝ) (s u : I → ℕ) :
    0 ≤ signed μ G M α (twice s) u :=
  mul_nonneg (wt_pos _ _ _ _).le (even_first_nonneg μ G hp _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E_nonneg (hp : ∀ i x, 0 ≤ μ i x) (M α : ℝ) : 0 ≤ E μ G M α :=
  tsum_nonneg fun _ => tsum_nonneg fun _ => even_nonneg μ G hp _ _ _ _
include hμ h1 hM hα
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Z_le_A : Z (w M α) μ G ≤ A μ G M α := by
  rw [Z_series μ G hμ h1 hM hα]
  have hs := signed_summable μ G hμ h1 hM hα
  have hp := positive_summable μ G hμ h1 hM hα
  exact hs.prod.tsum_le_tsum (fun s => (hs.prod_factor s).tsum_le_tsum
    (fun u => (le_abs_self _).trans (signed_abs μ G hμ M α s u)) (hp.prod_factor s)) hp.prod
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem A_le_E (hr : Real.exp (2 * α / M) ≤ 2) :
    A μ G M α ≤ 9 ^ Fintype.card I * E μ G M α := by
  have hs : Summable (Function.uncurry (signed μ G M α)) :=
    signed_summable μ G hμ h1 hM hα
  have hp : Summable (Function.uncurry (positive μ G M α)) :=
    positive_summable μ G hμ h1 hM hα
  let c := (3:ℝ) ^ Fintype.card I
  have hc : 0 ≤ c := by unfold c; positivity
  have hstep (s : I → ℕ) : (∑' u, signed μ G M α (twice s) u) ≤
      c * (∑' u, signed μ G M α (twice s) (twice u)) := by
    refine le_trans ?_ (row_compare μ G hμ hM hα hr (twice s))
    exact (hs.prod_factor _).tsum_le_tsum (fun u =>
      (le_abs_self _).trans (signed_abs μ G hμ M α _ u)) (hp.prod_factor _)
  have H : A μ G M α ≤ c * c * E μ G M α := by
    change (∑' s, ∑' u, positive μ G M α s u) ≤
      c * c * (∑' s, ∑' u, signed μ G M α (twice s) (twice u))
    exact Proof82DoubleSeriesBound (D := I → ℕ)
      (f := positive μ G M α) (g := signed μ G M α) (a := twice (I := I))
      hp hs twice_injective hc (row_compare μ G hμ hM hα hr) hstep
      (signed_symm μ G M α)
  calc
    _ ≤ c * c * E μ G M α := H
    _ = _ := by
      unfold c
      rw [← mul_pow]
      norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signed_floor (hscale : 4 * α ≤ M) :
    E μ G M α ≤ Z (w M α) μ G + Real.exp (-(M / (128 * α))) * A μ G M α := by
  let ε := Real.exp (-(M / (128 * α)))
  let S := fun s => ∑' u, signed μ G M α s u
  let P := fun s => ∑' u, positive μ G M α s u
  have hs := signed_summable μ G hμ h1 hM hα
  have hp := positive_summable μ G hμ h1 hM hα
  have hh := subseries2 hs twice_injective twice_injective
  have hsum : Summable (fun s => S s + ε * P s) := hs.prod.add (hp.prod.mul_left ε)
  have hn (s : I → ℕ) : 0 ≤ S s + ε * P s := by
    have h : -ε * P s ≤ S s := row_floor μ G hμ hM hα (Real.exp_pos _).le
      (F_comparison hM hα hscale) s
    linarith
  calc
    _ ≤ ∑' s, (S (twice s) + ε * P (twice s)) := by
      apply hh.prod.tsum_le_tsum _ (hsum.comp_injective twice_injective)
      intro s
      have hsub : (∑' u, signed μ G M α (twice s) (twice u)) ≤ S (twice s) :=
        tsum_comp_le_tsum_of_inj (hs.prod_factor (twice s))
          (even_nonneg μ G hμ M α s) twice_injective
      exact le_add_of_le_of_nonneg hsub (mul_nonneg (Real.exp_pos _).le
        (tsum_nonneg fun _ => positive_nonneg μ G hμ _ _ _ _))
    _ ≤ ∑' s, (S s + ε * P s) := tsum_comp_le_tsum_of_inj hsum hn twice_injective
    _ = _ := by
      rw [Z_series μ G hμ h1 hM hα, Summable.tsum_add (show Summable S from hs.prod)
        ((show Summable P from hp.prod).mul_left ε), tsum_mul_left]
      rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compare (hscale : 4 * α ≤ M) (hr : Real.exp (2 * α / M) ≤ 2)
    (hl : Real.exp (-(M / (128 * α))) * 9 ^ Fintype.card I ≤ 1/2) :
    1/2 * E μ G M α ≤ Z (w M α) μ G ∧ Z (w M α) μ G ≤ 9 ^ Fintype.card I * E μ G M α := by
  have hu := A_le_E μ G hμ h1 hM hα hr
  refine ⟨?_, (Z_le_A μ G hμ h1 hM hα).trans hu⟩
  have ht := mul_le_mul_of_nonneg_left hu (Real.exp_pos (-(M / (128 * α)))).le
  rw [← mul_assoc] at ht
  have h' := ht.trans (mul_le_mul_of_nonneg_right hl (E_nonneg μ G hμ _ _))
  linarith only [h', signed_floor μ G hμ h1 hM hα hscale]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem A_le_Z (hscale : 4 * α ≤ M) (hr : Real.exp (2 * α / M) ≤ 2)
    (hl : Real.exp (-(M / (128 * α))) * 9 ^ Fintype.card I ≤ 1/2) :
    A μ G M α ≤ 2 * 9 ^ Fintype.card I * Z (w M α) μ G := by
  have hlo := (compare μ G hμ h1 hM hα hscale hr hl).1
  refine (A_le_E μ G hμ h1 hM hα hr).trans ?_
  have hc : 0 ≤ (9:ℝ) ^ Fintype.card I := by positivity
  linarith only [mul_le_mul_of_nonneg_left hlo hc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E_empty_lower : Real.exp (-α * Fintype.card I / M) ≤ E μ G M α := by
  let k := ⌊(M+1)/2⌋₊
  have ha : (k:ℝ) ≤ (M+1)/2 := Nat.floor_le (by positivity)
  have hb : (M+1)/2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hc : (((2*k:ℕ) : ℝ) - M)^2 ≤ 1 := by
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ M+1-2*(k:ℝ) by linarith)
      (show 0 ≤ 2*(k:ℝ)+1-M by linarith)]
  have hw : Real.exp (-α / M) ≤ w M α (2*k) := by
    rw [w, Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (by nlinarith) hM.le
  have hs := signed_summable μ G hμ h1 hM hα
  have hh := subseries2 hs twice_injective twice_injective
  calc
    _ = Real.exp (-α / M) ^ Fintype.card I := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ w M α (2*k) ^ Fintype.card I := pow_le_pow_left₀ (Real.exp_pos _).le hw _
    _ = signed μ G M α (twice 0) (twice (fun _ => k)) := by
      rw [← positive_even, positive, show twice (0 : I → ℕ) = 0 by ext; simp [twice],
        empty_major μ G h1]
      simp [wt, B, twice]
    _ ≤ ∑' u, signed μ G M α (twice 0) (twice u) :=
      (hh.prod_factor 0).le_tsum _ (fun _ _ => even_nonneg μ G hμ _ _ _ _)
    _ ≤ _ := hh.prod.le_tsum _ (fun _ _ => tsum_nonneg fun _ => even_nonneg μ G hμ _ _ _ _)
omit hM hα in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Z_lower {K δ W : ℝ} (H : Room K M α δ W (Fintype.card I)) :
    3/8 ≤ Z (w M α) μ G := by
  have he := H.near.trans (E_empty_lower μ G hμ h1 H.Mpos H.αpos)
  have hz := (compare μ G hμ h1 H.Mpos H.αpos H.scale H.ratio H.small).1
  linarith
end
end Parity
end Bounty.Regular82
end SourceParityCompare
section SourceParityMarked
namespace Bounty.Regular82
namespace Parity
open Finset Series
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V] {M α : ℝ} {h : ℕ}
variable (G : SimpleGraph V) (D : Finset (I → ℕ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_pattern (hM : 0 < M) (hα : 1 ≤ α) (hscale : 4 * α ≤ M)
    (hr : Real.exp (2 * α / M) ≤ 2)
    (hl : Real.exp (-(M / (128 * α))) * 9 ^ Fintype.card I ≤ 1/2)
    {μ : I → V → ℝ} (hμ : Tilt.Law μ)
    (T : Tilt.Test I V h) (a : (Fin h → I) → ℝ) (ha : ∀ f, 0 ≤ a f)
    (hs : ∀ n ∈ D, ∀ j : Fin h ↪ Pos n,
      (∑ Y, if T n j Y then ∏ i, μ (classes j i) (Y i) else 0) ≤ a (classes j)) :
    Tilt.em (w M α) G D μ (Tilt.stop T) ≤
      (2 * price M α)^h * (∑ f, a f) * (2 * 9 ^ Fintype.card I * Z (w M α) μ G) := by
  have hp : 0 < α := by linarith
  have he := envelope_series μ G hμ.nonneg hμ.total hM hp
  refine (aggregate G hμ hM hα D T a ha hs he).trans ?_
  exact mul_le_mul_of_nonneg_left (A_le_Z μ G hμ.nonneg hμ.total hM hp hscale hr hl)
    (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (price_pos hM _).le) _)
      (sum_nonneg (fun f _ => ha f)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked (h : ℕ) (hM : 0 < M) (hα : 1 ≤ α) (hscale : 4 * α ≤ M)
    (hr : Real.exp (2 * α / M) ≤ 2)
    (hl : Real.exp (-(M / (128 * α))) * 9 ^ Fintype.card I ≤ 1/2) :
    Tilt.Marked (w M α) G D h (markCost M α (Fintype.card I) h) := by
  intro μ hμ T a ha hs
  refine (marked_pattern G D hM hα hscale hr hl hμ T (fun _ => a) (fun _ => ha) hs).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  unfold markCost price
  simp only [mul_pow]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem room_marked (h : ℕ) {K δ W : ℝ} (H : Room K M α δ W (Fintype.card I)) :
    Tilt.Marked (w M α) G D h (markCost M α (Fintype.card I) h) :=
  marked G D h H.Mpos (by linarith [H.αlarge]) H.scale H.ratio H.small
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_total {K δ W : ℝ} (H : Room K M α δ W (Fintype.card I))
    {μ : I → V → ℝ} (hμ : Tilt.Law μ) (T : Tilt.Test I V h) {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ n, ∀ j : Fin h ↪ Pos n,
      (∑ Y, if T n j Y then ∏ i, μ (classes j i) (Y i) else 0) ≤ a) :
    (∑' n : I → ℕ, ∑ X, if Tilt.stop T n X then Tilt.term (w M α) G μ n X else 0) ≤
      markCost M α (Fintype.card I) h * a * Z (w M α) μ G := by
  apply Real.tsum_le_of_sum_le
  · intro n
    refine sum_nonneg fun X _ => ?_
    split
    · exact Tilt.term_nonneg (fun k => (w_pos _ _ k).le) hμ n X
    · exact le_rfl
  · intro S
    exact room_marked G S h H μ hμ T a ha (fun n _ j => hs n j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_pattern {K δ W : ℝ} (H : Room K M α δ W (Fintype.card I))
    {μ : I → V → ℝ} (hμ : Tilt.Law μ)
    (f : Fin h → I) (T : Tilt.Test I V h) {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ n ∈ D, ∀ j ∈ markedFiber n f,
      (∑ Y, if T n j Y then ∏ i, μ (classes j i) (Y i) else 0) ≤ a) :
    (∑ n ∈ D, ∑ j ∈ markedFiber n f, ∑ X,
      if T n j (X ∘ j) then Tilt.term (w M α) G μ n X else 0) ≤
      (2 * price M α)^h * a * (2 * 9 ^ Fintype.card I * Z (w M α) μ G) := by
  let q := fun n : I → ℕ => base M α n * envelope μ G n
  have hp : ∀ n, 0 ≤ q n := fun n =>
    mul_nonneg (base_pos _ _ _).le (envelope_nonneg μ G hμ.nonneg _)
  have hq : HasSum q (A μ G M α) := envelope_series μ G hμ.nonneg hμ.total H.Mpos H.αpos
  calc
    _ ≤ ∑ n ∈ D, (2 * price M α)^h * a *
        (if markCount f ≤ n then q (n - markCount f) else 0) :=
      sum_le_sum fun n hn => mark_pattern G hμ H.Mpos (by linarith [H.αlarge]) n f T ha (hs n hn)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((shift_sum D _ hp hq).trans
          (A_le_Z μ G hμ.nonneg hμ.total H.Mpos H.αpos H.scale H.ratio H.small))
        (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (price_pos H.Mpos _).le) _) ha)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_total {K δ W : ℝ} (H : Room K M α δ W (Fintype.card I))
    {μ : I → V → ℝ} (hμ : Tilt.Law μ) (T : Tilt.Test I V h) {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ n, ∀ j : Fin h ↪ Pos n,
      (∑ Y, if T n j Y then ∏ i, μ (classes j i) (Y i) else 0) ≤ a) :
    (∑' n : I → ℕ, ∑ j : Fin h ↪ Pos n, ∑ X,
      if T n j (X ∘ j) then Tilt.term (w M α) G μ n X else 0) ≤
      markCost M α (Fintype.card I) h * a * Z (w M α) μ G := by
  apply Real.tsum_le_of_sum_le
  · intro n
    refine sum_nonneg fun j _ => sum_nonneg fun X _ => ?_
    split
    · exact Tilt.term_nonneg (fun k => (w_pos _ _ k).le) hμ n X
    · exact le_rfl
  · intro S
    calc
      _ = ∑ f : Fin h → I, ∑ n ∈ S, ∑ j ∈ markedFiber n f,
          ∑ X, if T n j (X ∘ j) then Tilt.term (w M α) G μ n X else 0 := by
        rw [sum_comm (s := univ) (t := S)]
        refine sum_congr rfl fun n _ => ?_
        exact (sum_fiberwise univ (classes (n := n) (h := h)) _).symm
      _ ≤ ∑ _f : Fin h → I, (2 * price M α)^h * a *
          (2 * 9 ^ Fintype.card I * Z (w M α) μ G) :=
        sum_le_sum fun f _ => ordered_pattern G S H hμ f T ha (fun n _ j _ => hs n j)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        unfold markCost price
        simp only [mul_pow]
        ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem generating_comparison {K δ W : ℝ} (H : Room K M α δ W (Fintype.card I))
    {μ : I → V → ℝ} (hμ : Tilt.Law μ) :
    Z (w M α) μ G = (∑' s : I → ℕ, ∑ X : Pos s → V,
      prob μ s X * ∏ i, F M α (s i) (response μ G X i)) ∧
    (∑' s : I → ℕ, ∑ X : Pos s → V,
      prob μ s X * ∏ i, F M α (s i) |response μ G X i|) ≤ 9 ^ Fintype.card I * E μ G M α := by
  constructor
  · rw [Z_series μ G hμ.nonneg hμ.total H.Mpos H.αpos]
    exact tsum_congr (signed_row μ G H.Mpos H.αpos)
  · refine le_trans (le_of_eq ?_) (A_le_E μ G hμ.nonneg hμ.total H.Mpos H.αpos H.ratio)
    exact (tsum_congr (positive_row μ G H.Mpos H.αpos)).symm
end
end Parity
end Bounty.Regular82
end SourceParityMarked
section SourceSeriesExponents
namespace Bounty.Regular82.Series
open Real Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem room_of_large {L K b : ℝ} {m : ℕ} (hb : 1 < b)
    (hL : 1000 ≤ L) (hK : 0 < K) (hl : L = log K)
    (hbig : 10000 * (L^(2*b+2))^3 ≤ K)
    (hm : L^(b+2) ≤ (m : ℝ)) (hm' : (m : ℝ) ≤ 3*L^(b+2)) :
    Room K (K / m) (10^6 / (L^(-b))^2) (L^(-b)) (L^(2*b+2)) m := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hW : L ≤ L^(2*b+2) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hL1
      (by linarith : (1 : ℝ) ≤ 2*b+2)
  have hδ : 0 < L^(-b) := by positivity
  have hδ' : L^(-b) ≤ 1 := by
    simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
      (by linarith : -b ≤ 0)
  have hδ2 : (10:ℝ)^6 ≤ (L^(-b))^2 * L^(2*b+2) := by
    rw [← rpow_mul_natCast hL0.le, ← rpow_add hL0]
    rw [show -b * ((2:ℕ):ℝ) + (2*b+2) = 2 by push_cast; ring, rpow_two]
    nlinarith
  have hm1 := (one_le_rpow hL1 (by linarith : 0 ≤ b+2)).trans hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hmδ : 4 ≤ L^(-b) * m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hδ.le)
    rw [← rpow_add hL0, show -b + (b+2) = 2 by ring, rpow_two]
    nlinarith
  have hmW : (m : ℝ) ≤ L^(2*b+2) := by
    have hLb : L ≤ L^b := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hL1 hb.le
    refine hm'.trans ((mul_le_mul_of_nonneg_right (by linarith : 3 ≤ L^b)
      (by positivity : 0 ≤ L^(b+2))).trans_eq ?_)
    rw [← rpow_add hL0, show b + (b+2) = 2*b+2 by ring]
  refine ⟨hL.trans hW, hm1, hmW, hδ, hδ', hδ2, ?_, ?_, div_mul_cancel₀ _ hm0.ne',
    ?_, ?_, hbig⟩
  · exact (le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right
      (by positivity) (pow_le_one₀ hδ.le hδ'))
  · exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hδ2)
  · apply (div_le_iff₀ hm0).mpr
    linarith [mul_le_mul_of_nonneg_right hmδ hK.le]
  · exact (exp_log hK).symm.le.trans (exp_le_exp.mpr (hl.symm.le.trans hW))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_room {b c e : ℝ} (hb : 1 < b) (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ K : ℝ in atTop, ∀ m : ℕ, (log K)^(b+2) ≤ m → (m:ℝ) ≤ 3*(log K)^(b+2) →
      let L := log K
      let W := L^(2*b+2)
      Room K (K/m) (10^6 / (L^(-b))^2) (L^(-b)) W m ∧
      100 ≤ c * W ∧ 100 ≤ e * W ∧ W^2 ≤ L^(4*b+5) ∧ 100*W ≤ L^(10*b+20) := by
  have ho := (isLittleO_log_rpow_rpow_atTop ((2*b+2)*3) (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1/10000)
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually_ge_atTop 1000,
    tendsto_log_atTop.eventually_ge_atTop (100/c),
    tendsto_log_atTop.eventually_ge_atTop (100/e), ho] with K hK hL hc' he' hk
  intro m hm hm'
  have hp : 0 < log K := by linarith
  have hL1 : 1 ≤ log K := by linarith
  have hbig : 10000 * ((log K)^(2*b+2))^3 ≤ K := by
    rw [Real.norm_of_nonneg (by positivity), rpow_one, Real.norm_of_nonneg hK.le] at hk
    rw [← rpow_mul_natCast hp.le]
    push_cast
    linarith
  have hW : log K ≤ (log K)^(2*b+2) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hL1
      (by linarith : (1:ℝ) ≤ 2*b+2)
  refine ⟨room_of_large hb hL hK rfl hbig hm hm', ?_, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hc).mp (hc'.trans hW)
  · rw [mul_comm]
    exact (div_le_iff₀ he).mp (he'.trans hW)
  · rw [← rpow_mul_natCast hp.le]
    apply rpow_le_rpow_of_exponent_le hL1
    push_cast
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 100 ≤ log K)
      (by positivity : 0 ≤ (log K)^(2*b+2))) ?_
    rw [mul_comm, ← rpow_add_one hp.ne']
    exact rpow_le_rpow_of_exponent_le hL1 (by linarith)
end
end Bounty.Regular82.Series
end SourceSeriesExponents
section SourceSeriesMarked
namespace Bounty.Regular82.Series
open Real
noncomputable section
namespace Room
variable {K M α δ W : ℝ} {m : ℕ} (H : Room K M α δ W m)
include H
omit H in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem self_le_exp (x : ℝ) : x ≤ exp x := by linarith [Real.add_one_le_exp x]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two : 2 ≤ exp W := by linarith [H.Wlarge, (self_le_exp W)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dim : (m : ℝ) ≤ exp W := H.mle.trans (self_le_exp W)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem d_le {d : ℝ} (hd : d ≤ 2 / (δ/10000)) : d ≤ W := by
  apply hd.trans
  apply (div_le_iff₀ (div_pos H.δpos (by norm_num))).mpr
  have h := mul_le_of_le_one_right H.δpos.le H.δle
  linarith [H.δstrong, mul_le_mul_of_nonneg_right h H.Wpos.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost (h : ℕ) :
    markCost M α m h ≤ exp (10*W + h*(6*W)) := by
  have hm : M ≤ K := (le_mul_of_one_le_right H.Mpos.le H.mpos).trans_eq H.MK
  have hM : M + 1 ≤ exp (2*W) := by
    rw [two_mul, exp_add]
    nlinarith [H.two, H.Kle]
  have hj : 2 * m * (M+1) * exp (2*α) ≤ exp (6*W) := by
    have hp := H.Mpos
    calc
      _ ≤ exp W * exp W * exp (2*W) * exp (2*W) := by
        gcongr <;> first | exact H.two | exact H.dim | exact hM | exact H.αle
      _ = _ := by rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
  unfold markCost
  have hp := H.Mpos
  calc
    _ ≤ exp W * exp (9*W) * exp (6*W)^h := by
      gcongr <;> first | exact H.two | exact H.nine
    _ = _ := by rw [← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_decay {c : ℝ} (hc : 100 ≤ c * W) :
    100 * W ≤ c * K := by
  have hc' : 0 < c := pos_of_mul_pos_left (by linarith : 0 < c*W) H.Wpos.le
  have h : W^2 ≤ K := by
    have h' := mul_le_mul_of_nonneg_right (by linarith [H.Wlarge] : 1 ≤ W) (sq_nonneg W)
    linarith [H.big, sq_nonneg W]
  linarith [mul_le_mul_of_nonneg_right hc H.Wpos.le, mul_le_mul_of_nonneg_left h hc'.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem decay : exp (-W) ≤ 1/8 := by
  rw [exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [H.Wlarge, (self_le_exp W)])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem collision {c d : ℝ} (hc : 100 ≤ c * W) (hd : d ≤ 2 / (δ/10000)) :
    markCost M α m 2 * (exp d * exp (-(c*K))) ≤ 1/8 := by
  refine le_trans (mul_le_mul_of_nonneg_right (H.cost 2) (by positivity)) (le_trans ?_ H.decay)
  rw [← exp_add, ← exp_add, exp_le_exp]
  push_cast
  linarith [H.large_decay hc, H.d_le hd, H.Wpos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tests {J e d : ℝ} (he : 100 ≤ e * W) (hJ : W^2 ≤ J)
    (hd : d ≤ 2 / (δ/10000)) :
    (∑ h ∈ Finset.Icc 1 ⌊K/J⌋₊, markCost M α m h * (exp d ^ h * exp (-(e*K)))) ≤ 1/8 := by
  have hp := H.Kpos
  have hJ1 : 1 ≤ J := (one_le_pow₀ (by linarith [H.Wlarge] : 1 ≤ W)).trans hJ
  have hJ0 : 0 < J := by linarith
  have he' : 0 < e := pos_of_mul_pos_left (by linarith : 0 < e*W) H.Wpos.le
  have hfloor : (⌊K/J⌋₊ : ℝ) ≤ K/J := Nat.floor_le (by positivity)
  calc
    _ ≤ ∑ _h ∈ Finset.Icc 1 ⌊K/J⌋₊, exp (-2*W) := by
      apply Finset.sum_le_sum
      intro h hh
      have hh' : (h : ℝ) ≤ K/J :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hh).2) hfloor
      have hK : (h:ℝ) * W^2 ≤ K := (mul_le_mul_of_nonneg_left hJ
        (Nat.cast_nonneg h)).trans ((le_div_iff₀ hJ0).mp hh')
      have her : 100*(h:ℝ)*W ≤ e*K := by
        linarith [mul_le_mul_of_nonneg_left hK he'.le,
          mul_le_mul_of_nonneg_right he (mul_nonneg (Nat.cast_nonneg h) H.Wpos.le)]
      refine (mul_le_mul_of_nonneg_right (H.cost h) (by positivity)).trans ?_
      rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
      linarith [H.large_decay he, H.Wpos, mul_le_mul_of_nonneg_left (H.d_le hd) (Nat.cast_nonneg h),
        mul_nonneg (Nat.cast_nonneg h) H.Wpos.le]
    _ ≤ exp W * exp (-2*W) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (hfloor.trans ((div_le_self hp.le hJ1).trans H.Kle))
        (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, show W + -2*W = -W by ring]
      exact H.decay
end Room
end
end Bounty.Regular82.Series
end SourceSeriesMarked
section SourceSeriesRows
namespace Bounty.Regular82.Series
open Real
noncomputable section
namespace Room
variable {K M α δ W : ℝ} {m : ℕ} (H : Room K M α δ W m)
include H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem population_loss {R d : ℝ} (hR : 100*W ≤ R) (hd : d ≤ 2 / (δ/10000)) :
    m * (exp d * (exp (-R)^2 * exp d)) / (δ/10)^2 ≤ exp (-90*W) := by
  have hδ := H.δpos
  have hinv : ((δ/10)^2)⁻¹ ≤ W := by
    rw [inv_eq_one_div, div_le_iff₀ (by positivity : 0 < (δ/10)^2)]
    linarith [H.δstrong]
  rw [div_eq_mul_inv]
  calc
    _ ≤ exp W * (exp d * (exp (-R)^2 * exp d)) * exp W :=
      mul_le_mul (mul_le_mul_of_nonneg_right H.dim (by positivity)) (hinv.trans (self_le_exp W))
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [sq, ← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      linarith [H.d_le hd, H.Wpos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_loss :
    4 * exp (-(δ^2 * K * (1 / 32 - 1 / 80000))) ≤ exp (-90*W) := by
  have hK : 10000 * W^2 ≤ K := by
    have h := mul_le_mul_of_nonneg_right (by linarith [H.Wlarge] : 1 ≤ W) (sq_nonneg W)
    linarith [H.big]
  have hδ : 10000 * W ≤ δ^2 * K := by
    linarith [mul_le_mul_of_nonneg_left hK (sq_nonneg δ),
      mul_le_mul_of_nonneg_right H.δstrong H.Wpos.le, H.Wpos]
  calc
    _ ≤ exp W * exp (-(δ^2 * K * (1 / 32 - 1 / 80000))) :=
      mul_le_mul_of_nonneg_right (by linarith [H.Wlarge, (self_le_exp W)]) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith [H.Wpos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree {R d : ℝ} (hR : 100*W ≤ R) (hd : d ≤ 2 / (δ/10000)) :
    (m * (markCost M α m 1 * exp (δ/8))) * rowRemainder m d R δ K +
      rowRemainder m d R δ K / δ ≤ 1/8 := by
  have hp := H.Mpos
  have hδ := H.δpos
  have hrem : rowRemainder m d R δ K ≤ exp (-89*W) := by
    unfold rowRemainder
    refine (add_le_add (H.population_loss hR hd) H.tilt_loss).trans ?_
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_right H.two (exp_pos _).le).trans_eq ?_
    rw [← exp_add, show W + -90*W = -89*W by ring]
  have hne : 0 ≤ rowRemainder m d R δ K := by unfold rowRemainder; positivity
  have hinv : δ⁻¹ ≤ exp (18*W) := by
    have h : δ⁻¹ ≤ W := by
      rw [inv_eq_one_div, div_le_iff₀ hδ]
      linarith [H.δstrong, mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hδ.le H.δle) H.Wpos.le]
    exact h.trans ((self_le_exp W).trans (exp_le_exp.mpr (by linarith [H.Wpos])))
  have hfac : m * (markCost M α m 1 * exp (δ/8)) ≤ exp (18*W) := by
    have hh := exp_le_exp.mpr (by linarith [H.δle, H.Wlarge] : δ/8 ≤ W)
    refine (mul_le_mul H.dim (mul_le_mul (H.cost 1) hh (exp_pos _).le (exp_pos _).le)
      (by unfold markCost; positivity) (exp_pos _).le).trans_eq ?_
    rw [← exp_add, ← exp_add, Nat.cast_one]
    congr 1
    ring
  rw [div_eq_mul_inv _ δ, mul_comm (rowRemainder m d R δ K) δ⁻¹, ← add_mul]
  have hsum := add_le_add hfac hinv
  rw [← two_mul] at hsum
  refine (mul_le_mul hsum hrem hne (by positivity)).trans (le_trans ?_ H.decay)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H.two
    (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith [H.Wpos]
end Room
end
end Bounty.Regular82.Series
end SourceSeriesRows
