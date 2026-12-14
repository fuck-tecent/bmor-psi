import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.DyadicBoxes
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.SampleClose

/-! Fine cells and marked rows in the positive collision count.
The first moment on the rows is taken only after selecting a band for the
second moment on the cells. Cell witnesses always use the full table. -/

namespace Worst23.Dyad

open Finset WnqmGoldbach19.Collision WnqmGoldbach19.Sample
open WnqmGoldbach19.Boxes (depth)

variable {α : Type} {U : Finset α} {f : α → ℕ} {L : ℕ} {V : Finset α}

/-- The entire half-open dyadic band, excluding zero weights. -/
structure Bucket (U : Finset α) (f : α → ℕ) (L : ℕ) (V : Finset α) : Prop where
  dyadic : ∃ j : ℕ, L = 2^j
  nonempty : V.Nonempty
  mem : ∀ x, x ∈ V ↔ x ∈ U ∧ L ≤ f x ∧ f x < 2*L

theorem Bucket.pos (h : Bucket U f L V) : 0 < L := by
  obtain ⟨j,rfl⟩ := h.dyadic
  positivity

theorem Bucket.subset (h : Bucket U f L V) : V ⊆ U :=
  fun x hx => ((h.mem x).mp hx).1

theorem Bucket.bounds (h : Bucket U f L V) {x : α} (hx : x ∈ V) :
    L ≤ f x ∧ f x < 2*L := ((h.mem x).mp hx).2

theorem Bucket.lower (h : Bucket U f L V) (k : ℕ) :
    V.card * L^k ≤ ∑ x ∈ V, f x ^ k := by
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ hx => Nat.pow_le_pow_left (h.bounds hx).1 k

theorem Bucket.lower_total (h : Bucket U f L V) (k : ℕ) :
    V.card * L^k ≤ ∑ x ∈ U, f x ^ k :=
  (h.lower k).trans (sum_le_sum_of_subset_of_nonneg h.subset (fun _ _ _ => Nat.zero_le _))

theorem Bucket.upper (h : Bucket U f L V) (k : ℕ) :
    (∑ x ∈ V, f x ^ k) ≤ V.card * (2*L)^k := by
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ hx => Nat.pow_le_pow_left (h.bounds hx).2.le k

/-- Select a band for a positive integral moment, losing only the number
of possible base-two logarithms. -/
theorem exists_bucket (U : Finset α) (f : α → ℕ) {X k : ℕ}
    (hf : ∀ x ∈ U, f x ≤ X) (hk : 0 < k) (hp : 0 < ∑ x ∈ U, f x ^ k) :
    ∃ L V, Bucket U f L V ∧ (∑ x ∈ U, f x ^ k) ≤ depth X * (V.card * (2*L)^k) := by
  let A := U.filter fun x => f x ≠ 0
  let g (x : α) := Nat.log 2 (f x)
  let F (j : ℕ) := A.filter fun x => g x = j
  let W (j : ℕ) := ∑ x ∈ F j, f x ^ k
  have hg (x : α) (hx : x ∈ A) : g x ∈ range (depth X) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hf x (mem_filter.mp hx).1)))
  obtain ⟨j,_,hmax⟩ := exists_max_image (range (depth X)) W
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have htop : (∑ x ∈ U, f x ^ k) ≤ depth X * W j := calc
    _ = ∑ x ∈ A, f x ^ k := by
      symm
      exact sum_filter_of_ne fun x _ hn he => hn (by rw [he,zero_pow hk.ne'])
    _ = ∑ i ∈ range (depth X), W i := sum_by_label A _ g hg (fun x => f x ^ k)
    _ ≤ ∑ _i ∈ range (depth X), W j := sum_le_sum hmax
    _ = _ := by simp
  have hne : (F j).Nonempty := by
    by_contra hn
    have h := hp.trans_le htop
    simp [W,not_nonempty_iff_eq_empty.mp hn] at h
  have hb : Bucket U f (2^j) (F j) := by
    refine ⟨⟨j,rfl⟩,hne,fun x => ?_⟩
    simp only [F,A,g,mem_filter]
    constructor
    · rintro ⟨⟨hx,hfx⟩,he⟩
      rw [← he]
      refine ⟨hx,Nat.pow_log_le_self 2 hfx,?_⟩
      rw [mul_comm,← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
    · rintro ⟨hx,hl,hu⟩
      refine ⟨⟨hx,((show 0 < 2^j by positivity).trans_le hl).ne'⟩,?_⟩
      exact Nat.log_eq_of_pow_le_of_lt_pow hl (by rwa [pow_succ,mul_comm])
  exact ⟨_,_,hb,htop.trans (Nat.mul_le_mul_left _ (hb.upper k))⟩


noncomputable def witnesses (θ : ℕ → (AddCircle (1:ℝ))) (Q S : Finset ℕ) (D y : ℕ) : Finset (ℕ × ℕ) :=
  (Q ×ˢ S).filter fun p => cell D (p.2 • θ p.1) = y

noncomputable def marks (θ : ℕ → (AddCircle (1:ℝ))) (S : Finset ℕ) (D : ℕ) (T : Finset ℕ) (i : ℕ) : Finset ℕ :=
  S.filter fun s => cell D (s • θ i) ∈ T

theorem incidence (θ : ℕ → (AddCircle (1:ℝ))) (Q S : Finset ℕ) (D : ℕ) (T : Finset ℕ) :
    (∑ y ∈ T, (witnesses θ Q S D y).card) = ∑ i ∈ Q, (marks θ S D T i).card := by
  unfold witnesses marks
  rw [sum_card_fiberwise_eq_card_filter,card_filter,sum_product]
  simp only [card_filter]

/-- For the reverse comparison the cells themselves, without their
neighbors, already give close ordered pairs. -/
theorem bins_close_pairs (I : Finset (ℕ × ℕ)) (x : ℕ × ℕ → (AddCircle (1:ℝ))) {B : ℝ} {D : ℕ}
    (hB : 1 ≤ B) (hD : D = ⌈1024 * B⌉₊) :
    energy I (fun p => cell D (x p)) D ≤ closePairs I x B := by
  let g (p : ℕ × ℕ) := cell D (x p)
  have hb : 0 < 8*B := by linarith only [hB]
  have hd : 8*B ≤ (D:ℝ) := by
    rw [hD]
    exact le_trans (by linarith only [hB]) (Nat.le_ceil (1024 * B))
  have hd' := Nat.cast_pos.mp (hb.trans_le hd)
  have hg (p) (_ : p ∈ I) : g p ∈ range D := mem_range.mpr (cell_lt hd' _)
  calc
    _ = ∑ p ∈ I, n I g (g p) := by
      rw [sum_by_label I (range D) g hg]
      refine sum_congr rfl fun y _ => ?_
      unfold n
      rw [sq,← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ _ := by
      refine sum_le_sum fun p _ => Nat.cast_le.mpr (card_le_card ?_)
      intro q hq
      obtain ⟨hq,he⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq,(cell_close hd' he.symm).le.trans (one_div_le_one_div_of_le hb hd)⟩

/-- Product comparisons before passing to exponents in (9). The cell
bucket counts witnesses in `Q`, not just in `R₀`. -/
structure Selection (θ : ℕ → (AddCircle (1:ℝ))) (Q S : Finset ℕ) (B : ℝ) (D L M : ℕ)
    (T R₀ : Finset ℕ) : Prop where
  cells : Bucket (range D) (fun y => (witnesses θ Q S D y).card) L T
  rows : Bucket Q (fun i => (marks θ S D T i).card) M R₀
  collision_lower : (T.card:ℝ) * (L:ℝ)^2 ≤ closePairs (Q ×ˢ S) (fun p => p.2 • θ p.1) B
  collision_upper : closePairs (Q ×ˢ S) (fun p => p.2 • θ p.1) B ≤
    4096 * (depth (Q.card * S.card):ℝ) * T.card * (L:ℝ)^2
  cells_le_rows : T.card * L ≤ 2 * depth S.card * R₀.card * M
  rows_le_cells : R₀.card * M ≤ 2 * T.card * L

theorem select (θ : ℕ → (AddCircle (1:ℝ))) (Q S : Finset ℕ) {B : ℝ} {D : ℕ}
    (hB : 1 ≤ B) (hD : D = ⌈1024 * B⌉₊)
    (hE : 0 < closePairs (Q ×ˢ S) (fun p => p.2 • θ p.1) B) :
    ∃ L M T R₀, Selection θ Q S B D L M T R₀ := by
  let x (p : ℕ × ℕ) := p.2 • θ p.1
  let c (y : ℕ) := (witnesses θ Q S D y).card
  have hid : energy (Q ×ˢ S) (fun p => cell D (x p)) D =
      ((∑ y ∈ range D, c y ^ 2 : ℕ):ℝ) := by
    simp only [Nat.cast_sum,Nat.cast_pow]
    rfl
  have hu := close_pairs_bins (Q ×ˢ S) x hB hD
  rw [hid] at hu
  have hp : 0 < ∑ y ∈ range D, c y ^ 2 :=
    Nat.cast_pos.mp (pos_of_mul_pos_right (hE.trans_le hu) (by norm_num))
  have hc (y) (_ : y ∈ range D) : c y ≤ Q.card * S.card := by
    rw [← card_product]
    exact card_filter_le ..
  obtain ⟨L,T,ht,htmax⟩ := exists_bucket (range D) c hc (by decide : 0 < 2) hp
  let a (i : ℕ) := (marks θ S D T i).card
  have hsum : (∑ y ∈ T, c y) = ∑ i ∈ Q, a i := incidence θ Q S D T
  have hl : T.card * L ≤ ∑ i ∈ Q, a i := by
    rw [← hsum]
    simpa only [pow_one] using ht.lower 1
  have ha (i) (_ : i ∈ Q) : a i ≤ S.card := card_filter_le ..
  have hp' : 0 < ∑ i ∈ Q, a i ^ 1 := by
    simpa only [pow_one] using (Nat.mul_pos (card_pos.mpr ht.nonempty) ht.pos).trans_le hl
  obtain ⟨M,R₀,hr,hrmax⟩ := exists_bucket Q a ha (by decide : 0 < 1) hp'
  refine ⟨L,M,T,R₀,ht,hr,?_,?_,?_,?_⟩
  · apply le_trans _ (bins_close_pairs (Q ×ˢ S) x hB hD)
    rw [hid]
    exact_mod_cast ht.lower_total 2
  · apply hu.trans
    have hb := (Nat.cast_le (α:=ℝ)).mpr htmax
    apply (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1024)).trans_eq
    push_cast
    ring
  · simp only [pow_one] at hrmax
    exact (hl.trans hrmax).trans_eq (by ring)
  · calc
      _ ≤ ∑ i ∈ Q, a i := by simpa only [pow_one] using hr.lower_total 1
      _ = ∑ y ∈ T, c y := hsum.symm
      _ ≤ T.card * (2*L) := by simpa only [pow_one] using ht.upper 1
      _ = _ := by ring

variable {θ : ℕ → (AddCircle (1:ℝ))} {Q S T R₀ : Finset ℕ} {B : ℝ} {D M : ℕ}

theorem Selection.M_le (h : Selection θ Q S B D L M T R₀) : M ≤ S.card := by
  obtain ⟨i,hi⟩ := h.rows.nonempty
  exact (h.rows.bounds hi).1.trans (card_filter_le ..)

theorem Selection.L_le (h : Selection θ Q S B D L M T R₀) {C : ℝ}
    (hcap : ∀ y ∈ T, ((witnesses θ Q S D y).card:ℝ) ≤ C) : (L:ℝ) ≤ C := by
  obtain ⟨y,hy⟩ := h.cells.nonempty
  exact (Nat.cast_le.mpr (h.cells.bounds hy).1).trans (hcap y hy)

/-- The mark sets can be thinned simultaneously to size `M`, without
thinning the witnesses used to complete the first leg of a record. -/
theorem Selection.exact_marks (h : Selection θ Q S B D L M T R₀) :
    ∃ A : ℕ → Finset ℕ, ∀ i ∈ R₀, (A i).card = M ∧
      ∀ s ∈ A i, s ∈ S ∧ cell D (s • θ i) ∈ T := by
  have he (i) (hi : i ∈ R₀) := exists_subset_card_eq (h.rows.bounds hi).1
  choose! A hsub hcard using he
  exact ⟨A,fun i hi => ⟨hcard i hi,fun _ hs => mem_filter.mp (hsub i hi hs)⟩⟩


end Worst23.Dyad
