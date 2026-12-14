import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailCard
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMoment

/-! Once the least prime is selected, mark each of the other primes in
turn. Their logarithms add up to at least the denominator in the
majorant, so this replaces the thin slab of products by a single interval
estimate and an unrestricted elementary symmetric sum. -/

open Finset
open scoped Classical
noncomputable section
namespace Wang2.Tail

variable {P A : Finset ℕ} {x w : ℕ → ℝ} {Z θ τ t : ℝ}

def gap (θ t : ℝ) (x : ℕ → ℝ) (s : Finset ℕ) := θ - 3*t - ∑ p ∈ s, x p

def stems (θ τ t : ℝ) (x : ℕ → ℝ) (A : Finset ℕ) :=
  A.powerset.filter fun s => 7 ≤ s.card ∧ Even (s.card - 1) ∧
    0 ≤ gap θ t x s ∧ 2 * gap θ t x s ≤ t - τ

def stemValue (θ t : ℝ) (x w : ℕ → ℝ) (s : Finset ℕ) :=
  (∏ q ∈ s, w q) * fee t (gap θ t x s)

def stemSum (θ τ t : ℝ) (x w : ℕ → ℝ) (A : Finset ℕ) :=
  ∑ s ∈ stems θ τ t x A, stemValue θ t x w s

private theorem gap_erase {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) :
    gap θ t x (s.erase p) - x p = gap θ t x s := by
  unfold gap
  rw [← add_sum_erase s x hp]
  ring

theorem stem_nonneg (hw : ∀ i ∈ A, 0 ≤ w i) (ht : 0 ≤ t) :
    0 ≤ stemSum θ τ t x w A := by
  refine sum_nonneg fun s hs => ?_
  obtain ⟨hs',_,_,h,_⟩ := mem_filter.mp hs
  exact mul_nonneg (prod_nonneg fun i hi => hw i (mem_powerset.mp hs' hi)) (fee_nonneg ht h)

private theorem stem_mark (hm : Measure P x w Z) (hA : A ⊆ P) (hh : ∀ i ∈ A, t ≤ x i)
    (ht : 0.01 ≤ t) (hτ : 0 ≤ τ) (hτ' : τ ≤ t) (hθ : 0.579 ≤ θ) (hθ' : θ ≤ 1) :
    (0.579 - 3.5*t) * stemSum θ τ t x w A ≤
      (∑ s ∈ evenTail A, ∏ i ∈ s, w i) * charge (width τ t) := by
  let B (s : Finset ℕ) := A.filter fun i =>
    0 ≤ gap θ t x s - x i ∧ 2*(gap θ t x s - x i) ≤ t - τ
  let f (s : Finset ℕ) (i : ℕ) :=
    (∏ j ∈ s, w j) * (w i * x i * fee t (gap θ t x s - x i))
  have hw : ∀ i ∈ A, 0 ≤ w i := fun i hi => hm.nn i (hA hi)
  have ht' : 0 ≤ t := by linarith
  have hu : ∀ s ∈ evenTail A, s ⊆ A := fun _ hs => mem_powerset.mp (mem_filter.mp hs).1
  calc
    _ ≤ ∑ s ∈ stems θ τ t x A, ∑ i ∈ s, f (s.erase i) i := by
      unfold stemSum
      rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      obtain ⟨hs', _, _, h1, h2⟩ := mem_filter.mp hs
      have hsum : 0.579 - 3.5*t ≤ ∑ i ∈ s, x i := by unfold gap at h2; linarith
      have hv : 0 ≤ stemValue θ t x w s :=
        mul_nonneg (prod_nonneg fun i hi => hw i (mem_powerset.mp hs' hi)) (fee_nonneg ht' h1)
      refine (mul_le_mul_of_nonneg_right hsum hv).trans_eq ?_
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      unfold stemValue f
      rw [gap_erase hi, ← mul_prod_erase s w hi]
      ring
    _ ≤ ∑ s ∈ evenTail A, ∑ i ∈ B s, f s i := by
      refine sum_marked B ?_ f ?_
      · intro s hs i hi
        obtain ⟨hs', h7, hE, h1, h2⟩ := mem_filter.mp hs
        have ha := mem_powerset.mp hs'
        refine ⟨mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans ha), ?_⟩,
          mem_filter.mpr ⟨ha hi, ?_⟩⟩
        · rw [card_erase_of_mem hi]
          exact ⟨by omega,hE⟩
        · rw [gap_erase hi]
          exact ⟨h1,h2⟩
      · intro s hs i hi
        obtain ⟨hi', h1, _⟩ := mem_filter.mp hi
        exact mul_nonneg (prod_nonneg fun j hj => hw j (hu s hs hj))
          (mul_nonneg (mul_nonneg (hw i hi') (ht'.trans (hh i hi'))) (fee_nonneg ht' h1))
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun s hs => ?_
      unfold f
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i hi => hw i (hu s hs hi))
      refine marked_fee hm ((filter_subset _ A).trans hA) ht hτ' ?_ ?_
      · have : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => ht'.trans (hh i (hu s hs hi))
        unfold gap
        linarith
      · exact fun i hi => ⟨hh i (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩

def firsts (P : Finset ℕ) (x : ℕ → ℝ) (τ : ℝ) :=
  P.filter fun p => τ ≤ x p ∧ x p ≤ 0.05801

def upper (P : Finset ℕ) (x : ℕ → ℝ) (t : ℝ) :=
  P.filter fun q => t ≤ x q

def price (P : Finset ℕ) (x w : ℕ → ℝ) (θ τ : ℝ) (p : ℕ) :=
  w p * stemSum θ τ (x p) x w (upper P x (x p))

def admissible (P : Finset ℕ) (x w : ℕ → ℝ) (θ τ : ℝ) (F : Finset ℕ → ℝ)
    (s : Finset ℕ) : Prop :=
  s ⊆ P ∧ 8 ≤ s.card ∧ Even s.card ∧
    ∃ p ∈ s, (∀ q ∈ s, x p ≤ x q) ∧
      let t := x p
      let Δ := θ - ∑ q ∈ s, x q - 2*t
      0 ≤ Δ ∧ 2*Δ ≤ t - τ ∧ F s ≤ (∏ q ∈ s, w q) * fee t Δ

private theorem select_one {F : Finset ℕ → ℝ} {s : Finset ℕ}
    (hθ : θ ≤ 0.5801) (hτ : 0 ≤ τ) (hs : admissible P x w θ τ F s) :
    ∃ p ∈ firsts P x τ, p ∈ s ∧ s.erase p ∈ stems θ τ (x p) x (upper P x (x p)) ∧
      F s ≤ w p * stemValue θ (x p) x w (s.erase p) := by
  obtain ⟨hs,h8,he,p,hp,hmin,h1,h2,h3⟩ := hs
  have hx : τ ≤ x p := by linarith
  have hsum : 8*x p ≤ ∑ i ∈ s, x i := by
    calc
      _ ≤ (s.card:ℝ)*x p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h8) (hτ.trans hx)
      _ = ∑ _i ∈ s, x p := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hmin
  have eq : gap θ (x p) x (s.erase p) = θ - ∑ i ∈ s, x i - 2*x p := by
    unfold gap
    rw [← add_sum_erase s x hp]
    ring
  refine ⟨p, mem_filter.mpr ⟨hs hp, hx, by linarith⟩, hp, mem_filter.mpr
    ⟨mem_powerset.mpr ?_, ?_⟩, ?_⟩
  · exact fun i hi => mem_filter.mpr ⟨hs (mem_of_mem_erase hi), hmin i (mem_of_mem_erase hi)⟩
  · rw [card_erase_of_mem hp, eq]
    refine ⟨by omega, ?_, h1, h2⟩
    rw [Nat.even_iff] at he ⊢
    omega
  · unfold stemValue
    rw [eq, ← mul_assoc, mul_prod_erase s w hp]
    exact h3

theorem select_sum (hm : Measure P x w Z) (hθ : θ ≤ 0.5801) (hτ : 0 ≤ τ)
    {F : Finset ℕ → ℝ} {Fs : Finset (Finset ℕ)}
    (h : ∀ s ∈ Fs, admissible P x w θ τ F s) :
    (∑ s ∈ Fs, F s) ≤ ∑ p ∈ firsts P x τ, price P x w θ τ p := by
  let j (s : Finset ℕ) := if hs : s ∈ Fs then (select_one hθ hτ (h s hs)).choose else 0
  have hj : ∀ s ∈ Fs, j s ∈ firsts P x τ ∧ j s ∈ s ∧
      s.erase (j s) ∈ stems θ τ (x (j s)) x (upper P x (x (j s))) ∧
      F s ≤ w (j s) * stemValue θ (x (j s)) x w (s.erase (j s)) := by
    intro s hs
    dsimp only [j]
    rw [dite_eq_left hs]
    exact (select_one hθ hτ (h s hs)).choose_spec
  unfold price stemSum
  simp_rw [mul_sum]
  rw [sum_sigma' (firsts P x τ) (fun p => stems θ τ (x p) x (upper P x (x p)))]
  refine sum_inj_le (S := Fs) (f := F)
    (g := fun e : Σ _p : ℕ, Finset ℕ => w e.1 * stemValue θ (x e.1) x w e.2)
    (fun s => ⟨j s, s.erase (j s)⟩)
    (fun s hs => mem_sigma.mpr ⟨(hj s hs).1, (hj s hs).2.2.1⟩) ?_ ?_ ?_
  · intro s hs u hu he
    simp only [Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨he,heu⟩ := he
    calc
      s = insert (j s) (s.erase (j s)) := (insert_erase (hj s hs).2.1).symm
      _ = _ := by rw [heu, he, insert_erase (hj u hu).2.1]
  · rintro ⟨p,s⟩ hps
    obtain ⟨hp,hs⟩ := mem_sigma.mp hps
    obtain ⟨hp',hτ',_⟩ := mem_filter.mp hp
    obtain ⟨hs',_,_,hgap,_⟩ := mem_filter.mp hs
    exact mul_nonneg (hm.nn p hp') (mul_nonneg (prod_nonneg fun i hi =>
      hm.nn i (mem_filter.mp (mem_powerset.mp hs' hi)).1) (fee_nonneg (hτ.trans hτ') hgap))
  · exact fun s hs => (hj s hs).2.2.2

def major (τ b m : ℝ) := 1.101 * m^6 / 720 * charge (width τ b) / (0.579 - 3.5*b)

theorem major_nonneg {b m : ℝ} (hτ : 0 ≤ τ) (hb : τ ≤ b) (hb' : b ≤ 0.1) :
    0 ≤ major τ b m := by
  have hd : 0 < 0.579 - 3.5*b := by linarith
  have hy := charge_nonneg (width_nonneg (hτ.trans hb) hb)
  unfold major
  positivity

theorem price_nonneg (hm : Measure P x w Z) (hτ : 0 ≤ τ)
    {p : ℕ} (hp : p ∈ firsts P x τ) : 0 ≤ price P x w θ τ p := by
  obtain ⟨hp',ht,_⟩ := mem_filter.mp hp
  exact mul_nonneg (hm.nn _ hp') (stem_nonneg (fun i hi => hm.nn i (mem_filter.mp hi).1)
    (hτ.trans ht))

theorem price_le (hm : Measure P x w Z) (hZ : Z ≤ 1) (hθ : 0.579 ≤ θ)
    (hθ' : θ ≤ 1) (hτ : 0.01 ≤ τ)
    {a b m : ℝ} {p : ℕ} (hp : p ∈ firsts P x τ) (ha : τ ≤ a)
    (ht : a ≤ x p) (ht' : x p ≤ b) (hb : b ≤ 0.1)
    (hl : Real.log (Z/a) + 1/10^10 ≤ m) (hm' : m ≤ 2.25) :
    price P x w θ τ p ≤ w p * major τ b m := by
  have hp' := (mem_filter.mp hp).1
  have hta := hτ.trans ha
  have ht0 : 0 < x p := by linarith
  have hb0 : 0 < b := ht0.trans_le ht'
  have hn : 0 ≤ τ := by linarith
  let A := upper P x (x p)
  have hh : ∀ i ∈ A, x p ≤ x i := fun _ hi => (mem_filter.mp hi).2
  have hA : A ⊆ P := filter_subset _ _
  have ha' : a ≤ Z := ht.trans (hm.cap p hp')
  have hw : ∀ i ∈ A, 0 ≤ w i := fun i hi => hm.nn i (hA hi)
  have hsum : (∑ i ∈ A, w i) ≤ m := by
    refine le_trans ?_ ((hm.weights a Z hta ha' hZ).trans hl)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => hm.nn i (mem_filter.mp hi).1)
    exact fun i hi => mem_filter.mpr ⟨hA hi, ht.trans (hh i hi), hm.cap i (hA hi)⟩
  have he := moment_even hw (hsum.trans hm')
  have hwid : width τ (x p) ≤ width τ b := by
    unfold width
    gcongr 1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hc := charge_mono (width_nonneg ht0.le (ha.trans ht)) hwid
  have he' : (∑ s ∈ evenTail A, ∏ i ∈ s, w i) ≤ 1.101 * m^6 / 720 := by
    refine he.trans ?_
    have := sum_nonneg hw
    gcongr
  apply mul_le_mul_of_nonneg_left _ (hm.nn p hp')
  unfold major
  rw [le_div_iff₀ (by linarith), mul_comm]
  refine (mul_le_mul_of_nonneg_right (by linarith : 0.579 - 3.5*b ≤ 0.579 - 3.5*x p)
    (stem_nonneg hw ht0.le)).trans ?_
  refine (stem_mark hm hA hh (hta.trans ht) hn (ha.trans ht) hθ hθ').trans ?_
  exact mul_le_mul he' hc (charge_nonneg (width_nonneg ht0.le (ha.trans ht))) (by positivity)

end Wang2.Tail
