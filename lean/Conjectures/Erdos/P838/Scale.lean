import Conjectures.Erdos.P838.Doubling
import Conjectures.Erdos.P838.GeoRegular

/- Logarithmic normalization and passage between two arbitrary scales.
The logarithms in this development are natural throughout. -/
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Erdos838

def lnN (n : ℕ) : ℝ := Real.log n

lemma lnN_nonneg (n : ℕ) : 0 ≤ lnN n := Real.log_natCast_nonneg n

lemma lnN_mono {n m : ℕ} (h : n ≤ m) : lnN n ≤ lnN m := by
  by_cases hn : n = 0
  · simpa [lnN,hn] using lnN_nonneg m
  exact Real.log_le_log (by positivity : 0 < (n : ℝ)) (by exact_mod_cast h)

lemma lnN_pos {n : ℕ} (hn : 2 ≤ n) : 0 < lnN n :=
  Real.log_pos (by exact_mod_cast show 1 < n from hn)

lemma lnN_mono_all : Monotone lnN := fun _ _ => lnN_mono

lemma lnN_atTop : Tendsto lnN atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma lnN_mul {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    lnN (n*m) = lnN n + lnN m := by
  simp only [lnN, Nat.cast_mul]
  exact Real.log_mul (by positivity) (by positivity)

lemma lnN_pow (n m : ℕ) : lnN (n^m) = (m : ℝ) * lnN n := by
  simp only [lnN, Nat.cast_pow, Real.log_pow]

lemma lnN_two : 1/2 < lnN 2 ∧ lnN 2 < 1 := by
  simp only [lnN,Nat.cast_ofNat]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

lemma lnN_succ_le {n : ℕ} (hn : 0 < n) : lnN (n+1) ≤ lnN n + 1 := by
  have he := lnN_mono (show n+1 ≤ n*2 by omega)
  rw [lnN_mul hn (by decide)] at he
  exact he.trans (add_le_add_right lnN_two.2.le _)

lemma f_witness (n : ℕ) : ∃ S : Finset Pt, S.card = n ∧ Regular S ∧ numConvex S = f n := by
  obtain ⟨S,hc,hR⟩ := regular_exists n
  obtain ⟨T,ht,hN,he⟩ : ∃ T : Finset Pt, T.card = n ∧ NonTrilinear T ∧ numConvex T = f n :=
    Nat.sInf_mem (s := {m : ℕ | ∃ P : Finset Pt, P.card = n ∧ NonTrilinear P ∧ numConvex P = m})
      ⟨_,S,hc,hR.nonTrilinear,rfl⟩
  obtain ⟨Q,hq,hg,hf⟩ := exists_regular_same_counts hN
  exact ⟨Q,hq.trans ht,hg,hf.trans he⟩

lemma f_pos (n : ℕ) : 0 < f n := by
  obtain ⟨S,_,_,he⟩ := f_witness n
  rw [← he]
  exact numConvex_pos S

lemma f_mono : Monotone f := by
  intro a b h
  obtain ⟨S,hc,hR,he⟩ := f_witness b
  exact (f_le_of_le (h.trans hc.ge) hR.nonTrilinear).trans_eq he

lemma chains_le_powerset (cap : Bool) (S : Finset Pt) :
    (chains cap S).card ≤ 2^S.card :=
  (card_le_card (filter_subset _ _)).trans_eq (card_powerset _)

lemma g_one_bound : g 1 ≤ 4 := by
  obtain ⟨S,hc,_,he⟩ := g_witness 1
  rw [← he]
  have h1 := chains_le_powerset true S
  have h2 := chains_le_powerset false S
  rw [hc] at h1 h2
  exact Nat.mul_le_mul h1 h2

lemma ln_g_dyadic (k : ℕ) : lnN (g (2^k)) ≤ ((k : ℝ) + 2)^2 := by
  induction k with
  | zero =>
    rw [pow_zero]
    have h1 := lnN_mono g_one_bound
    rw [show (4 : ℕ) = 2^2 by decide, lnN_pow] at h1
    norm_num at *
    linarith [lnN_two.2]
  | succ k ih =>
    rw [pow_succ', Nat.cast_succ]
    have hp : 0 < (2 : ℕ)^k := by positivity
    have h := lnN_mono (Doubling.doubling (2^k))
    rw [lnN_mul (by positivity) (g_pos hp),lnN_pow] at h
    have hm : 2^k + 2 ≤ (2^k : ℕ) * 4 := by omega
    have hb := lnN_mono hm
    rw [lnN_mul hp (by decide), show (4 : ℕ) = 2^2 by decide, lnN_pow, lnN_pow] at hb
    have hk : 0 ≤ (k : ℝ) := by positivity
    have ht := mul_le_mul_of_nonneg_left lnN_two.2.le hk
    norm_num at h hb
    nlinarith [lnN_two.2]

lemma ln_g_bound {n : ℕ} (hn : 2 ≤ n) : lnN (g n) ≤ 64 * lnN n ^ 2 := by
  let k := Nat.log 2 n
  have hk : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.log_pos (by decide : 1 < (2 : ℕ)) hn
  have hkn : 2^k ≤ n := Nat.pow_log_le_self _ (by omega)
  have hlo := lnN_mono hkn
  rw [lnN_pow] at hlo
  have hhi := lnN_mono (g_mono (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n).le)
  refine hhi.trans ((ln_g_dyadic k.succ).trans ?_)
  rw [Nat.cast_succ]
  have hkl : (k : ℝ) ≤ 2 * lnN n := by nlinarith [lnN_two.1]
  have hka : (k : ℝ) + 1 + 2 ≤ 8 * lnN n := by linarith
  nlinarith [pow_le_pow_left₀ (by positivity) hka 2]

def normalized (n : ℕ) := lnN (f n) / lnN n ^ 2
def chainScore (S : Finset Pt) := lnN (prodCount S) / lnN S.card ^ 2

lemma normalized_nonneg (n : ℕ) : 0 ≤ normalized n :=
  div_nonneg (lnN_nonneg _) (sq_nonneg _)

lemma normalized_le_of_upper
    (h : ∀ S : Finset Pt, Regular S → numConvex S ≤ prodCount S + 1)
    {n : ℕ} (hn : 2 ≤ n) : normalized n ≤ 68 := by
  obtain ⟨S,hc,hR,he⟩ := g_witness n
  have h1 := (f_le hc hR.nonTrilinear).trans (h S hR)
  rw [he] at h1
  have h2 := (lnN_mono h1).trans (lnN_succ_le (g_pos (by omega)))
  have h3 := lnN_mono hn
  apply (div_le_iff₀ (pow_pos (lnN_pos hn) 2)).mpr
  nlinarith [lnN_two.1,ln_g_bound hn]

def Extraction : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∀ᶠ n in atTop,
    ∃ S : Finset Pt, Regular S ∧ N ≤ S.card ∧ chainScore S ≤ normalized n + ε

def Restriction : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
    ∀ S : Finset Pt, S.card = n → Regular S → chainScore S ≤ 70 → normalized m ≤ chainScore S + ε

lemma tends_of_comparison (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 2 ≤ n → a n ≤ 68)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop, a m ≤ a n + ε) :
    Tendsto a atTop (𝓝 (liminf a atTop)) := by
  have hu : IsCoboundedUnder (· ≥ ·) atTop a := by
    apply isCoboundedUnder_ge_of_le (atTop : Filter ℕ) (f := a) (x := max (max (a 0) (a 1)) 68)
    intro n
    by_cases h : 2 ≤ n
    · exact le_max_of_le_right (hb _ h)
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl|rfl
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
  have hl : IsBoundedUnder (· ≥ ·) atTop a := ⟨0, eventually_map.mpr (.of_forall ha)⟩
  refine tendsto_order.mpr ⟨fun _ h => eventually_lt_of_lt_liminf h hl,?_⟩
  intro b hb'
  let ε := (b - liminf a atTop)/2
  filter_upwards [hc ε (by dsimp [ε]; linarith)] with m hm
  have he : a m - ε ≤ liminf a atTop := le_liminf_of_le hu
    (hm.mono fun n hn => by linarith)
  dsimp [ε] at he
  linarith

theorem convergence
    (h : ∀ S : Finset Pt, Regular S → numConvex S ≤ prodCount S + 1)
    (hE : Extraction) (hR : Restriction) :
    ∃ c : ℝ, Tendsto normalized atTop (𝓝 c) := by
  refine ⟨_,tends_of_comparison normalized normalized_nonneg
    (fun _ hn => normalized_le_of_upper h hn) ?_⟩
  intro ε hε
  let δ := min 1 (ε/2)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [hR δ hd] with m hm
  obtain ⟨N,hN⟩ := eventually_atTop.1 hm
  filter_upwards [hE δ hd N,eventually_ge_atTop 2] with n he hn
  obtain ⟨S,hS,hN',hs⟩ := he
  have ht : chainScore S ≤ 70 := by
    linarith [normalized_le_of_upper h hn,show δ ≤ 1 from min_le_left _ _]
  have hu := hN S.card hN' S rfl hS ht
  linarith [show δ ≤ ε/2 from min_le_right _ _]

end Erdos838
