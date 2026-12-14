import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LinearRigidity

open Finset
open scoped Classical

namespace BilateralAnchor.Linear

theorem popular_count {ι : Type*} (S : Finset ι) (f : ι → ℕ) (B D : ℕ)
    (hb : 0 < B) (hf : ∀ i ∈ S, f i ≤ B)
    (hs : S.card * B ≤ D * ∑ i ∈ S, f i) :
    S.card ≤ 2*D * (S.filter fun i => B ≤ 2*D*f i).card := by
  have hu (i : ι) (hi : i ∈ S) :
      2*D*f i ≤ B + if B ≤ 2*D*f i then 2*D*B else 0 := by
    split
    · exact (Nat.mul_le_mul_left _ (hf i hi)).trans (Nat.le_add_left ..)
    · omega
  have h := sum_le_sum hu
  rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul] at h
  apply le_of_mul_le_mul_right _ hb
  nlinarith only [hs,h]

theorem fix_denominator {ι : Type*} (S : Finset ι) (f : ι → ℕ) (K : ℕ) (hk : 1 ≤ K)
    (hf : ∀ i ∈ S, 1 ≤ f i ∧ f i ≤ K) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ K ∧ S.card ≤ K * (S.filter fun i => f i = q).card := by
  have he : S.filter (fun i => f i ∈ Icc 1 K) = S :=
    filter_true_of_mem (fun i hi => mem_Icc.mpr (hf i hi))
  have hc : (Icc 1 K).card * S.card ≤
      K * ∑ q ∈ Icc 1 K, (S.filter fun i => f i = q).card := by
    rw [Nat.card_Icc, sum_card_fiberwise_eq_card_filter, he, Nat.add_sub_cancel]
  obtain ⟨q,hq,h⟩ := average_mul _ (nonempty_Icc.mpr hk) _ _ _ hc
  exact ⟨q,(mem_Icc.mp hq).1,(mem_Icc.mp hq).2,h⟩

noncomputable def adj (M : ℕ) (ε : ℝ) (f : ℕ → ℝ) (U : Finset ℕ) (y m : ℕ) :=
  (band M).filter fun n => y/m ∈ U ∧ y/n ∈ U ∧ Near (m*f (y/n)-n*f (y/m)) ε

noncomputable def links (M q : ℕ) (ε : ℝ) (f g : ℕ → ℝ) (U : Finset ℕ) (y : ℕ) :=
  (band M).filter fun m => y/m ∈ U ∧ Near (m*f y-q*g (y/m)) ε

structure Layer (Y M D q : ℕ) (ε : ℝ) (f g : ℕ → ℝ) (S U : Finset ℕ) : Prop where
  sub : S ⊆ range Y
  dense : Y ≤ D*S.card
  pos : 1 ≤ q
  small : q ≤ D
  deg : ∀ y ∈ S, M ≤ D*(links M q ε f g U y).card

def density (D : ℕ) := 4*D

def budget (D J : ℕ) := density D * (gap (density D))^(J+1)

theorem budget_ge (D J : ℕ) (hd : 1 ≤ D) :
    gap (density D) ≤ budget D J ∧ 2*D*gap (density D) ≤ budget D J := by
  have hd' : 1 ≤ density D := by unfold density; omega
  have h := le_self_pow₀ (show 1 ≤ gap (density D) from gap_pos hd') (Nat.succ_ne_zero J)
  unfold budget
  exact ⟨h.trans (Nat.le_mul_of_pos_left _ hd'),
    Nat.mul_le_mul (by unfold density; omega) h⟩

structure Ready (M D J : ℕ) (ε : ℝ) : Prop where
  pos : 1 ≤ D
  size : 3 * budget D J ≤ M
  room : cost (budget D J) (density D) ≤ M
  nonneg : 0 ≤ ε
  small : cost (budget D J) (density D) * ε ≤ 1
  iter : (M:ℝ) * (cost (budget D J) (density D) * ε)^J ≤ 1

noncomputable def precisionGain (D J : ℕ) (ε : ℝ) : ℝ :=
  cost (budget D J) (density D) * ε

theorem Ready.one (M D J : ℕ) (ε : ℝ) (g : ℕ → ℝ) (U : Finset ℕ) (y : ℕ)
    (h : Ready M D J ε)
    (hden : M^2 ≤ 2*D * ∑ m ∈ band M, (adj M ε g U y m).card) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ gap (density D) ∧ ∃ c : ℝ,
      M ≤ budget D J * (links M q (precisionGain D J ε / M) (fun _ => c) g U y).card := by
  have hd : 1 ≤ density D := by unfold density; have := h.pos; omega
  have hm : 0 < M := by
    have ha := (gap_pos hd).trans_le (budget_ge D J h.pos).1
    have := h.size
    omega
  let B := adj M ε g U y
  let S := (band M).filter fun m => M ≤ density D * (B m).card
  have hc : M ≤ density D*S.card := by
    have h' := popular_count (band M) (fun m => (B m).card) M (2*D) hm
      (fun m _ => (card_le_card (filter_subset ..)).trans (card_band M).le)
      (by rw [card_band, ← sq]; exact hden)
    rw [card_band, show 2*(2*D) = density D by unfold density; ring] at h'
    exact h'
  have hrow : Rows M (density D) ε (fun n => g (y/n)) (fun m => g (y/m)) B S :=
    ⟨filter_subset ..,fun _ _ => filter_subset ..,fun _ h₀ => (mem_filter.mp h₀).2,
      fun _ _ _ h₀ => (mem_filter.mp h₀).2.2.2⟩
  obtain ⟨q,hq,hq',c,T,ht,ht',hw⟩ := hrow.contagion hd hc (show
    density D*(gap (density D))^(J+1) ≤ budget D J from le_rfl) h.size h.room
    h.nonneg h.small h.iter
  refine ⟨q,hq,hq',c,ht'.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro m hmt
  have hne : (B m).Nonempty := by
    have hh := hrow.deg m (ht hmt)
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, mul_zero] at hh
    exact hm.not_ge hh
  obtain ⟨n,hn⟩ := hne
  refine mem_filter.mpr ⟨hrow.sub (ht hmt),(mem_filter.mp hn).2.1,?_⟩
  simpa only [neg_sub,precisionGain] using (hw m hmt).neg

end BilateralAnchor.Linear

open Finset
open scoped Classical

namespace BilateralAnchor.Linear

theorem lift_once (Y M D J : ℕ) (ε : ℝ) (g : ℕ → ℝ) (U : Finset ℕ)
    (h : Ready M D J ε)
    (hden : Y*M^2 ≤ D * ∑ y ∈ range Y, ∑ m ∈ band M, (adj M ε g U y m).card) :
    ∃ (q : ℕ) (f : ℕ → ℝ) (S : Finset ℕ),
      Layer Y M (budget D J) q (precisionGain D J ε / M) f g S U := by
  let t y := ∑ m ∈ band M, (adj M ε g U y m).card
  let R := (range Y).filter fun y => M^2 ≤ 2*D*t y
  have hd : 1 ≤ density D := by unfold density; have := h.pos; omega
  have hk : 1 ≤ gap (density D) := gap_pos hd
  have hm : 0 < M := by
    have ha := hk.trans (budget_ge D J h.pos).1
    have := h.size
    omega
  have ht (y : ℕ) (_hy : y ∈ range Y) : t y ≤ M^2 := by
    calc
      _ ≤ ∑ _ ∈ band M, M := sum_le_sum (fun m _ =>
        (card_le_card (filter_subset ..)).trans (card_band M).le)
      _ = _ := by rw [sum_const,smul_eq_mul,card_band,sq]
  have hr : Y ≤ 2*D*R.card := by
    simpa only [card_range] using popular_count (range Y) t (M^2) D
      (pow_pos hm 2) ht (by rw [card_range]; exact hden)
  have hn (y : ℕ) (hy : y ∈ R) :
      ∃ (q : ℕ) (c : ℝ), (1 ≤ q ∧ q ≤ gap (density D)) ∧ M ≤ budget D J *
        (links M q (precisionGain D J ε / M) (fun _ => c) g U y).card := by
    obtain ⟨q,hq,hq',c,hc⟩ := h.one M D J ε g U y (mem_filter.mp hy).2
    exact ⟨q,c,⟨hq,hq'⟩,hc⟩
  choose! p f hf using hn
  obtain ⟨q,hq,hq',hs⟩ := fix_denominator R p _ hk (fun i hi => (hf i hi).1)
  refine ⟨q,f,R.filter (fun i => p i = q), (filter_subset ..).trans (filter_subset ..),
    hr.trans ((Nat.mul_le_mul_left _ hs).trans ?_), hq,
    hq'.trans (budget_ge D J h.pos).1,?_⟩
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (budget_ge D J h.pos).2
  · intro y hy
    obtain ⟨hyr,hpy⟩ := mem_filter.mp hy
    rw [← hpy]
    exact (hf y hyr).2

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

def stretch (M : ℕ) := 4*M^2

theorem stretch_pos {M : ℕ} (h : 0 < M) : 0 < stretch M := by
  unfold stretch
  positivity

theorem floor_cancel (a b c : ℕ) (h : 0 < a) : a*b/c/a = b/c := by
  rw [Nat.div_div_eq_div_mul,mul_comm c a]
  exact Nat.mul_div_mul_left _ _ h

private theorem stretch_lower (M m y i : ℕ) (hm : m ∈ band M) (hi : i ∈ range M) :
    m*(stretch M*y/m+1+i)/stretch M = y := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
  have hi' := mem_range.mp hi
  have hr := stretch_pos (show 0 < M by omega)
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hr]
    have hu : m*(i+1) < stretch M := by
      unfold stretch
      nlinarith only [Nat.mul_le_mul h₂.le hi', pow_pos (show 0 < M by omega) 2]
    nlinarith only [Nat.mul_div_le (stretch M*y) m, hu]
  · rw [Nat.le_div_iff_mul_le hr]
    have hl : stretch M*y < (stretch M*y/m + 1)*m :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp (Nat.lt_succ_self _)
    nlinarith only [hl,Nat.zero_le (m*i)]

theorem stretch_many (M X m : ℕ) (hm : m ∈ band M) (T : Finset ℕ)
    (ht : ∀ y ∈ T, y/m < X) :
    T.card*M ≤ ((range (stretch M*X)).filter fun t => m*t/stretch M ∈ T).card := by
  let F (p : ℕ × ℕ) := stretch M*p.1/m+1+p.2
  have hf (p : ℕ × ℕ) (hp : p ∈ T ×ˢ range M) :
      m*F p/stretch M = p.1 :=
    stretch_lower M m p.1 p.2 hm (mem_product.mp hp).2
  rw [show T.card*M = (T ×ˢ range M).card by rw [card_product,card_range]]
  refine card_le_card_of_injOn F ?_ ?_
  · intro p hp
    have h := (mem_product.mp hp).1
    refine mem_filter.mpr ⟨mem_range.mpr ?_,by rw [hf p hp]; exact h⟩
    have hn : F p/stretch M < X := by
      rw [← floor_cancel m (F p) (stretch M) (by
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm; omega), hf p hp]
      exact ht _ h
    have hM : 0 < M := by obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm; omega
    rw [Nat.div_lt_iff_lt_mul (stretch_pos hM),mul_comm X] at hn
    exact hn
  · intro p hp q hq he
    have h₁ := hf p hp
    rw [he, hf q hq] at h₁
    apply Prod.ext h₁.symm
    unfold F at he
    rw [h₁] at he
    exact Nat.add_left_cancel he

theorem stretch_few (M m n : ℕ) (hm : m ∈ band M) (hn : n ∈ band M)
    (T Z : Finset ℕ) (ht : ∀ t ∈ T, m*n*t/stretch M ∈ Z) :
    T.card ≤ Z.card*4 := by
  have hM : 0 < M := by obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm; omega
  have hr := stretch_pos hM
  have hr' : stretch M ≤ m*n*4 := by
    unfold stretch
    nlinarith only [Nat.mul_le_mul (mem_Ico.mp hm).1 (mem_Ico.mp hn).1]
  have hf (t u : ℕ) (ht : m*n*t/stretch M = m*n*u/stretch M) : t < u + 4 := by
    have hl : m*n*t < (m*n*u/stretch M+1)*stretch M := by
      rw [← Nat.div_lt_iff_lt_mul hr, ht]
      exact Nat.lt_succ_self _
    by_contra! hf
    nlinarith only [Nat.div_mul_le_self (m*n*u) (stretch M), hl, hr',
      Nat.mul_le_mul_left (m*n) hf]
  rw [show Z.card*4 = (Z ×ˢ range 4).card by rw [card_product,card_range]]
  refine card_le_card_of_injOn (fun t => (m*n*t/stretch M,t % 4)) ?_ ?_
  · exact fun t h => mem_product.mpr ⟨ht t h, mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  · intro t _ u _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have ha := hf t u h₁
    have hb := hf u t h₁.symm
    omega

end BilateralAnchor.Linear

open Finset
open scoped Classical

namespace BilateralAnchor.Linear

theorem sum_count {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (F : ι → Finset κ) (h : ∀ i ∈ s, F i ⊆ t) :
    ∑ i ∈ s, (F i).card = ∑ j ∈ t, (s.filter fun i => j ∈ F i).card := by
  have ht (i : ι) (hi : i ∈ s) : t.filter (fun j => j ∈ F i) = F i := by
    ext j
    exact mem_filter.trans (and_iff_right_of_imp (fun hj => h i hi hj))
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, if j ∈ F i then 1 else 0 :=
      sum_congr rfl fun i hi => by rw [← sum_filter,ht i hi,sum_const,smul_eq_mul,mul_one]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_filter,sum_const,smul_eq_mul,mul_one]

namespace Layer

variable {X M D q : ℕ} {ε : ℝ} {f g : ℕ → ℝ} {S U : Finset ℕ}

private theorem amplified (h : Layer (2*M*X) M D q ε f g S U)
    (m n t : ℕ) (hm : m ∈ band M) (hn : n ∈ band M)
    (hm' : m*t/stretch M ∈ S) (hn' : n*t/stretch M ∈ S)
    (hm'' : m ∈ links M q ε f g U (m*t/stretch M))
    (hn'' : n ∈ links M q ε f g U (n*t/stretch M)) :
    m*n*t/stretch M ∈ range (2*M*(2*M*X)) ∧
      n ∈ adj M (2*ε) f S (m*n*t/stretch M) m := by
  have hp : 0 < m := by obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm; omega
  have hp' : 0 < n := by obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn; omega
  have hy : m*n*t/stretch M/m = n*t/stretch M := by
    rw [mul_assoc m, floor_cancel _ _ _ hp]
  have hy' : m*n*t/stretch M/n = m*t/stretch M := by
    rw [mul_comm m n, mul_assoc n, floor_cancel _ _ _ hp']
  constructor
  · rw [mem_range]
    have hl := mem_range.mp (h.sub hn')
    rw [← hy,Nat.div_lt_iff_lt_mul hp] at hl
    exact hl.trans_le ((Nat.mul_le_mul_left _ (mem_Ico.mp hm).2.le).trans (mul_comm ..).le)
  · unfold adj
    rw [mem_filter, hy, hy']
    refine ⟨hn,hn',hm',?_⟩
    have h₁ := (mem_filter.mp hm'').2.2
    have h₂ := (mem_filter.mp hn'').2.2
    rw [floor_cancel _ _ _ hp] at h₁
    rw [floor_cancel _ _ _ hp'] at h₂
    simpa only [sub_sub_sub_cancel_right, two_mul] using h₁.sub h₂

def loss (D : ℕ) := 16 * D^4

theorem count (h : Layer (2*M*X) M D q ε f g S U)
    (hm : 0 < M) (hx : 0 < X) (hu : U ⊆ range X) :
    2*M*(2*M*X)*M^2 ≤ loss D *
      ∑ z ∈ range (2*M*(2*M*X)), ∑ m ∈ band M, (adj M (2*ε) f S z m).card := by
  let L := links M q ε f g U
  let T m := S.filter (fun y => m ∈ L y)
  let A (m : ℕ) := (range (stretch M*X)).filter fun t => m*t/stretch M ∈ T m
  have ha (m : ℕ) (hmb : m ∈ band M) : (T m).card*M ≤ (A m).card := by
    refine stretch_many M X m hmb (T m) ?_
    intro y hy
    exact mem_range.mp (hu (mem_filter.mp (mem_filter.mp hy).2).2.1)
  have hsum : 2*M^3*X ≤ D^2 * ∑ m ∈ band M, (A m).card := by
    have h₁ := sum_le_sum h.deg
    change (∑ _ ∈ S, M) ≤ ∑ y ∈ S, D*(L y).card at h₁
    rw [sum_const,smul_eq_mul,← mul_sum,sum_count S (band M) L
      (fun _ _ => filter_subset ..)] at h₁
    have h₂ := sum_le_sum ha
    rw [← sum_mul] at h₂
    change S.card*M ≤ D*∑ m ∈ band M, (T m).card at h₁
    nlinarith only [Nat.mul_le_mul_right (M^2) h.dense,
      Nat.mul_le_mul_right (M*D) h₁, Nat.mul_le_mul_left (D^2) h₂]
  let Z := range (2*M*(2*M*X))
  let B (z m : ℕ) := adj M (2*ε) f S z m
  have hcol (m : ℕ) (hm' : m ∈ band M) : (∑ n ∈ band M, (A m ∩ A n).card) ≤
      (∑ z ∈ Z, (B z m).card)*4 := by
    rw [sum_count Z (band M) (fun z => B z m) (fun _ _ => filter_subset ..), sum_mul]
    refine sum_le_sum fun n hn => stretch_few M m n hm' hn _ _ ?_
    intro t ht
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ht
    obtain ⟨hy,hmy⟩ := mem_filter.mp (mem_filter.mp h₁).2
    obtain ⟨hz,hnz⟩ := mem_filter.mp (mem_filter.mp h₂).2
    exact mem_filter.mpr (h.amplified m n t hm' hn hy hz hmy hnz)
  have hh := sum_le_sum hcol
  rw [← sum_mul, sum_comm (s := band M) (t := Z)] at hh
  have hi := intersections (band M) (range (stretch M*X)) A (fun _ _ => filter_subset ..)
  rw [card_range] at hi
  have hsq := Nat.pow_le_pow_left hsum 2
  rw [mul_pow (D^2)] at hsq
  have hl := hsq.trans (Nat.mul_le_mul_left _ (hi.trans (Nat.mul_le_mul_left _ hh)))
  apply le_of_mul_le_mul_left _ (show 0 < M^2 * X by positivity)
  unfold stretch at hl
  unfold loss
  change M^2 * X * (2*M*(2*M*X)*M^2) ≤ M^2 * X *
    (16*D^4 * ∑ z ∈ Z, ∑ m ∈ band M, (B z m).card)
  exact (by convert hl using 1 <;> ring)

theorem extend (h : Layer (2*M*X) M D q ε f g S U)
    (hm : 0 < M) (hx : 0 < X) (hu : U ⊆ range X) {J : ℕ}
    (hr : Ready M (loss D) J (2*ε)) :
    ∃ (q' : ℕ) (f' : ℕ → ℝ) (S' : Finset ℕ),
      Layer (2*M*(2*M*X)) M (budget (loss D) J) q'
        (precisionGain (loss D) J (2*ε) / M) f' f S' S :=
  lift_once _ _ _ _ _ _ _ hr (h.count hm hx hu)

end Layer
end BilateralAnchor.Linear
