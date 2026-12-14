import Conjectures.Erdos.TotientMinimalFibersSubsequenceLimit.Layers

noncomputable section
namespace MinimalFibers
open Finset Filter
open scoped Classical

def mass (t : ℝ) (K : ℕ) := ∑ k ∈ Icc 1 K, ((N t k).card:ℝ)/(V t).card

lemma identity {t : ℝ} (ht : 1 ≤ t) (K : ℕ) :
    ((W t).card:ℝ)/(V t).card + mass t K + ((tail t K).card:ℝ)/(V t).card = 1 := by
  simp only [mass,div_eq_mul_inv,← sum_mul]
  simp only [← div_eq_mul_inv]
  rw [← add_div,← add_div,div_eq_iff (vpos ht).ne',one_mul]
  exact_mod_cast partition t K ht

lemma monoTail {t : ℝ} (ht : 1 ≤ t) {k K : ℕ} (hk : k ≤ K) :
    ((tail t K).card:ℝ) ≤ (tail t k).card := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro v hv
  obtain ⟨h1,h2⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨h1, lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (add_le_add_left (by exact_mod_cast hk : (k:ℝ) ≤ K) 1)
      (by linarith : 0 ≤ t)) h2⟩

theorem limits (x : ℕ → ℝ) (hx : Tendsto x atTop atTop)
    (b : ℕ → ℝ)
    (hb : ∀ k : ℕ, 0 < k →
      Tendsto (fun j => ((N (x j) k).card:ℝ)/(V (x j)).card) atTop (nhds (b k)))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K J : ℕ, ∀ j ≥ J,
      ((tail (x j) K).card:ℝ) ≤ ε*(V (x j)).card) :
    ∃ L : ℝ, Tendsto (fun K : ℕ => ∑ k ∈ Icc 1 K, b k) atTop (nhds L) ∧
    Tendsto (fun j => ((W (x j)).card:ℝ)/(V (x j)).card) atTop (nhds (1-L)) := by
  let B (K : ℕ) := ∑ k ∈ Icc 1 K, b k
  have hx' := hx.eventually (eventually_ge_atTop 1)
  have hlim (K : ℕ) : Tendsto (fun j => mass (x j) K) atTop (nhds (B K)) := by
    unfold B mass
    apply tendsto_finsetSum
    exact fun k hk => hb k (mem_Icc.mp hk).1
  have hmono : Monotone B := by
    apply monotone_nat_of_le_succ
    intro k
    unfold B
    rw [sum_Icc_succ_top (by omega)]
    exact le_add_of_nonneg_right (ge_of_tendsto (hb _ (Nat.succ_pos k))
      (Eventually.of_forall fun _ => by positivity))
  have hbound : BddAbove (Set.range B) := by
    refine ⟨1,?_⟩
    rintro _ ⟨K,rfl⟩
    apply le_of_tendsto (hlim K)
    filter_upwards [hx'] with j hj
    have h1 : 0 ≤ ((W (x j)).card:ℝ)/(V (x j)).card := by positivity
    have h2 : 0 ≤ ((tail (x j) K).card:ℝ)/(V (x j)).card := by positivity
    linarith [identity hj K]
  let L := ⨆ k, B k
  have hL : Tendsto B atTop (nhds L) := tendsto_atTop_ciSup hmono hbound
  refine ⟨L,hL,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨k,J,hJ⟩ := ht _ he
  obtain ⟨K,hK,hB⟩ := ((eventually_ge_atTop k).and
    (Metric.tendsto_nhds.mp hL _ he)).exists
  filter_upwards [hx',eventually_ge_atTop J,Metric.tendsto_nhds.mp (hlim K) _ he] with j hj hj' hm
  have h1 := (div_le_iff₀ (vpos hj)).mpr ((monoTail hj hK).trans (hJ j hj'))
  have h2 : 0 ≤ ((tail (x j) K).card:ℝ)/(V (x j)).card := by positivity
  rw [Real.dist_eq,abs_lt] at hB hm ⊢
  constructor <;> linarith [identity hj K]

end MinimalFibers

theorem Conjectures.Erdos.TotientMinimalFibersSubsequenceLimit : (by
  classical
  exact
    let tot := fun v : ℕ => ∃ n : ℕ, 0 < n ∧ Nat.totient n=v
    let ell := fun v : ℕ => if h : tot v then Nat.find h else 0
    let V := fun x : ℝ => (Finset.Icc 1 ⌊x⌋₊).filter tot

    let W := fun x : ℝ => (Finset.Icc 1 ⌊x⌋₊).image Nat.totient
    let N := fun (x : ℝ) (k : ℕ) => (V x).filter fun (v : ℕ) =>
      (k:ℝ)*x < ell v ∧ (ell v:ℝ) ≤ ((k:ℝ)+1)*x
    let tail := fun (x : ℝ) (K : ℕ) => (V x).filter fun (v : ℕ) =>
      ((K:ℝ)+1)*x < (ell v:ℝ)
    ∀ x : ℕ → ℝ, Filter.Tendsto x Filter.atTop Filter.atTop →
    ∀ b : ℕ → ℝ,
      (∀ k : ℕ, 0 < k →
        Filter.Tendsto (fun j => ((N (x j) k).card:ℝ)/(V (x j)).card) Filter.atTop (nhds (b k))) →
      (∀ ε : ℝ, 0 < ε → ∃ K J : ℕ, ∀ j ≥ J,
        ((tail (x j) K).card:ℝ) ≤ ε*(V (x j)).card) →
      ∃ L : ℝ,
        Filter.Tendsto (fun K : ℕ => ∑ k ∈ Finset.Icc 1 K, b k) Filter.atTop (nhds L) ∧
        Filter.Tendsto (fun j => ((W (x j)).card:ℝ)/(V (x j)).card) Filter.atTop (nhds (1-L))) := by
  intro tot ell V W N tail
  exact MinimalFibers.limits
