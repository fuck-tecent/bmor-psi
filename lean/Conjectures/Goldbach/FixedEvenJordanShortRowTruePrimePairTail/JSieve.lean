import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JError
open Real Finset RootPrime
open scoped Classical
noncomputable section
namespace JT
variable {T S : Finset ℕ} {y : ℝ} {t : ℕ → ℝ} {k N H : ℕ} {p : Fin k → ℕ}

abbrev rate (N : ℕ) (p : Fin k → ℕ) (t : ℕ → ℝ) (l : ℕ) :=
  (if l ∣ N then 1 else if ∃ i j : Fin k, i ≠ j ∧ Nat.ModEq l (p i) (p j)
    then 1 + t l else (k : ℝ) + t l) / (l : ℝ)
abbrev hit (N : ℕ) (p : Fin k → ℕ) (A : Finset ℕ) (r l : ℕ) :=
  (∃ i : Fin k, Nat.ModEq l (p i * r) N) ∨ (l ∈ A ∧ l ∣ r)
def test (T : Finset ℕ) (t : ℕ → ℝ) (r : ℕ) := ∏ l ∈ T.filter (·∣r), (1-t l)

lemma rate_good (N : ℕ) (p : Fin k → ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2)
    (hv : V T) (ha : ∀ l ∈ T, 0≤t l ∧ t l≤1) : good T (rate N p t) := by
  intro l hl
  have h5 : (5:ℝ)≤l := by exact_mod_cast (hv l hl).2
  have h0 : (0:ℝ)<l := by linarith
  have h1 : (1:ℝ)≤k := by exact_mod_cast hk
  have h2 : (k:ℝ)≤2 := by exact_mod_cast hk'
  obtain ⟨h3,h4⟩ := ha l hl
  unfold rate
  rw [lt_div_iff₀ h0,div_lt_iff₀ h0,div_le_div_iff_of_pos_right h0]
  split_ifs <;> constructor <;> first | linarith | constructor <;> linarith

lemma test_major (hy : 0<y) (ha : ∀ l ∈ T, 0≤t l ∧ t l≤1)
    {c : Finset ℕ → ℝ} (hc : c ∅ = 1)
    {r : ℕ} (hr : ∀ l ∈ T, ∀ i, ¬Nat.ModEq l (p i * r) N) :
    test T t r ≤ ∑ A ∈ T.powerset, prob T t A *
      (∑ B ∈ (fam T y).filter (fun B => ∀ l ∈ B, hit N p A r l), c B)^2 := by
  let U := T.filter (·∣r)
  have he := JShared.weightedMul T U t (fun _ b => if b then 0 else 1) (filter_subset _ _)
  simp only [ite_true,ite_false,mul_zero,mul_one,zero_add] at he
  unfold test
  rw [← he]
  apply sum_le_sum
  intro A hA
  apply mul_le_mul_of_nonneg_left _ (prob_nn ha (mem_powerset.mp hA))
  by_cases hx : ∃ l ∈ U, l ∈ A
  · obtain ⟨l,hl,hl'⟩ := hx
    apply le_trans _ (sq_nonneg _)
    exact le_of_eq (prod_eq_zero hl (by simp [hl']))
  have hu : (fam T y).filter (fun B => ∀ l ∈ B, hit N p A r l) = {∅} := by
    ext B
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hb,hh⟩
      apply eq_empty_of_forall_notMem
      intro l hl
      have ht := fs hb hl
      rcases hh l hl with ⟨i,hi⟩ | ⟨h1,h2⟩
      · exact hr l ht i hi
      exact hx ⟨l,mem_filter.mpr ⟨ht,h2⟩,h1⟩
    rintro rfl
    exact ⟨fe _ hy,by simp⟩
  rw [hu,sum_singleton,hc,one_pow]
  exact le_of_eq (prod_eq_one fun l hl => ite_eq_right (fun h => hx ⟨l,hl,h⟩))

lemma extend {I : Finset (Finset ℕ)} {g : Finset ℕ → ℕ → ℝ}
    (w : Finset ℕ → ℝ) (hw : ∀ A ∈ I, 0≤w A) (hs : S⊆Ico 0 H) :
    (∑ r ∈ S, ∑ A ∈ I, w A * g A r ^ 2) ≤
    ∑ A ∈ I, w A * ∑ r ∈ Ico 0 H, g A r ^ 2 := by
  rw [sum_comm]
  apply sum_le_sum
  intro A hA
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs fun r _ _ => sq_nonneg _) (hw _ hA)

lemma sieve (hy : 0<y) (ht : T ⊆ pool y) (hk : 1 ≤ k) (hk' : k ≤ 2)
    (ha : ∀ l ∈ T, 0≤t l ∧ t l≤1) (hp : ∀ l ∈ T, ∀ i, ¬ l∣p i)
    (hs : S⊆Ico 0 H) (hf : ∀ r ∈ S, ∀ l ∈ T, ∀ i, ¬Nat.ModEq l (p i*r) N) :
    (∑ r ∈ S, test T t r) ≤ H*(2*main T (rate N p t))+exp (48*y) := by
  have hv := (valid _).mono ht
  obtain ⟨c,hc,hd,he⟩ := sel hy ht (rate_good N p hk hk' hv ha)
  have hh := JShared.shared k N T p t (fam T y) c hk hk' (filter_subset _ _)
    (fun l hl => ⟨(hv _ hl).1,(hv _ hl).2,(ha _ hl).1,(ha _ hl).2,hp _ hl⟩) 0 H
  simp only [zero_add] at hh
  have hb := (le_abs_self _).trans (hh.trans (error_cost ht hd))
  apply le_trans (sum_le_sum fun r hr => test_major hy ha hc (hf r hr))
  apply le_trans (extend (g:=fun A r =>
    ∑ B ∈ (fam T y).filter (fun B => ∀ l ∈ B, hit N p A r l), c B) (prob T t)
    (fun _ hA => prob_nn ha (mem_powerset.mp hA)) hs)
  exact (sub_le_iff_le_add'.mp hb).trans (add_le_add_left (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg H)) _)

end JT
