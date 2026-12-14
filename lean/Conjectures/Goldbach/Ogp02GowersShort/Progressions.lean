import Conjectures.Goldbach.Ogp02GowersShort.Basic
import Conjectures.Goldbach.Anon02Twist

noncomputable section
namespace OGPWindow
open Finset
open scoped Classical

def LargeAP (X : ℕ) (f : ℕ → ℂ) (Y : ℝ) : Prop :=
  ∃ u d k : ℕ, 1 ≤ u ∧ 0 < d ∧ 0 < k ∧ u+(k-1)*d ≤ X ∧
    (X : ℝ)/Y ≤ ‖∑ i ∈ range k, f (u+i*d)‖

theorem LargeAP.mono {X : ℕ} {f : ℕ → ℂ} {Y Z : ℝ} (h : LargeAP X f Y)
    (hY : 0 < Y) (hYZ : Y ≤ Z) : LargeAP X f Z := by
  obtain ⟨u,d,k,hu,hd,hk,hle,hs⟩ := h
  exact ⟨u,d,k,hu,hd,hk,hle,(div_le_div_of_nonneg_left (by positivity) hY hYZ).trans hs⟩

theorem LargeAP.ext {X : ℕ} {f : ℕ → ℂ} {Y : ℝ} (h : LargeAP X f Y) :
    LargeAP X (extZero f) Y := by
  obtain ⟨u,d,k,hu,hd,hk,hle,hs⟩ := h
  refine ⟨u,d,k,hu,hd,hk,hle,?_⟩
  have he : ∑ i ∈ range k, extZero f (u+i*d) = ∑ i ∈ range k, f (u+i*d) := by
    exact sum_congr rfl fun i _ => ext_pos (by omega) _
  rwa [he]

theorem mertens_bound :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → B f →
      m₀ X f ≤ D + 2 * Real.log (Real.log X) := by
  obtain ⟨M,C,hC,H⟩ := OAI.JointDickman.primeReciprocalMertensInput
  refine ⟨1 + 2 * (|M| + C), by linarith [abs_nonneg M], ?_⟩
  intro X f hX hf
  have hx : (16 : ℝ) ≤ X := by exact_mod_cast hX
  have hhalf : 1 ≤ Real.log ((X:ℝ) / 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_le_log (by linarith : 0 < Real.log ((X:ℝ)/2))
    (Real.log_le_log (by linarith : (0:ℝ) < X/2) (by linarith : (X:ℝ)/2 ≤ X))
  have hc : C / Real.log ((X:ℝ)/2) ≤ C := div_le_self hC hhalf
  have h := (abs_le.mp (H ((X:ℝ)/2) (by linarith))).2
  apply (m_trivial hf hx (Real.log_nonneg (by linarith))).trans
  unfold primesTo
  linarith [le_abs_self M]

theorem ap_distance :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → B f → f 1 = 1 →
      (m₀ X f ≤ D + 2 * Real.log (Real.log X)) ∧
      ∀ Y : ℝ, 1 ≤ Y → LargeAP X f Y → m₀ X f ≤ D + 250 * Real.log Y := by
  obtain ⟨D,hD,htr⟩ := mertens_bound
  obtain ⟨A,C,hA,N,ht⟩ := Conjectures.Goldbach.Anon02Twist
  have hA0 : 0 < A := by linarith
  have ha := Real.log_nonneg hA.le
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  let K := D + 2 * N + |C| + 250 * (Real.log 4 + Real.log A)
  have dk : D ≤ K := by unfold K; linarith [abs_nonneg C, Nat.cast_nonneg (α := ℝ) N]
  refine ⟨K,hD.trans dk,?_⟩
  intro X f hX hf h1
  have hx : (16:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := by linarith
  have hxlog := log_one hx
  have htriv := htr X f hX hf
  refine ⟨by linarith,?_⟩
  intro Y hY hbig
  have hY0 : 0 < Y := by linarith
  have hy := Real.log_nonneg hY
  unfold K
  by_cases hN : N ≤ X
  · by_cases hw : A * Y ≤ Real.log X ^ (1/125:ℝ) / 4
    · have hAY : A ≤ A * Y := le_mul_of_one_le_right hA0.le hY
      have hyA : Y ≤ A * Y := le_mul_of_one_le_left hY0.le hA.le
      obtain ⟨u,d,k,hu,hd,hk,hend,hbig'⟩ := (hbig.mono hY0 hyA).ext
      obtain ⟨q,hq,hqY,χ,t,htY,hcost⟩ :=
        ht X u d k (A*Y) (extZero f) hN hAY hw hu hd hk hend hf.ext_bound
          ((ext_pos Nat.one_pos f).trans h1) hf.ext_mul hbig'
      have hm := (m_short_le hX hf (hA.le.trans hAY) hw hq hqY χ htY).trans hcost
      rw [Real.log_mul hA0.ne' hY0.ne'] at hm
      linarith [le_abs_self C, Nat.cast_nonneg (α := ℝ) N]
    · have hr : Real.log X ^ (1/125:ℝ) ≤ 4 * (A * Y) := by linarith
      have hl := Real.log_le_log (Real.rpow_pos_of_pos (by linarith : 0 < Real.log X) _) hr
      rw [Real.log_rpow (by linarith), Real.log_mul (by norm_num) (by positivity),
        Real.log_mul hA0.ne' hY0.ne'] at hl
      linarith [abs_nonneg C, Nat.cast_nonneg (α := ℝ) N]
  · have hxn : (X:ℝ) ≤ N := by exact_mod_cast (not_le.mp hN).le
    have hll := Real.log_le_sub_one_of_pos (show 0 < Real.log X by linarith)
    linarith [Real.log_le_sub_one_of_pos hx0, abs_nonneg C]

def height (η : ℝ) : ℝ := 1 - Real.log η

theorem height_one {η : ℝ} (hp : 0 < η) (hl : η ≤ 1) : 1 ≤ height η := by
  unfold height
  linarith [Real.log_nonpos hp.le hl]

def Detection (s : ℕ) (E : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → B f → f 1 = 1 →
    ∀ η : ℝ, 0 < η → η ≤ U s X f →
      Real.log (Real.log X) ≤ K * height η ^ E ∨
        LargeAP X f (Real.exp (K * height η ^ E))

def Bound (s : ℕ) (E : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → B f → f 1 = 1 →
    U s X f ≤ C * Real.exp (-c * (m₀ X f) ^ (1/E))

theorem Detection.bound {s : ℕ} {E : ℝ} (hE : 1 ≤ E) (hd : Detection s E) :
    Bound s E := by
  obtain ⟨K,hK,h⟩ := hd
  obtain ⟨D,hD,ha⟩ := ap_distance
  let T := D + 250 * K
  have hT : 0 < T := by unfold T; linarith
  have he : 0 < E := by linarith
  have ht := Real.rpow_pos_of_pos hT (1/E)
  refine ⟨Real.exp 1, (T ^ (1/E))⁻¹, Real.exp_pos _, inv_pos.mpr ht, ?_⟩
  intro X f hX hf h1
  rcases eq_or_lt_of_le (U_nonneg s X f) with h0 | hu
  · rw [← h0]
    exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hhu := height_one hu (U_le_one (by omega : 1 ≤ X) hf)
  have hr := Real.one_le_rpow hhu he.le
  have hcost : m₀ X f ≤ T * height (U s X f) ^ E := by
    obtain ⟨htr,hap⟩ := ha X f hX hf h1
    have hD' := le_mul_of_one_le_right (show 0 ≤ D by linarith) hr
    have hp : 0 ≤ K * height (U s X f) ^ E := mul_nonneg hK.le (by linarith)
    unfold T
    rcases h X f hX hf h1 _ hu le_rfl with hl | hl
    · linarith
    · have hy := hap _ (Real.one_le_exp hp) hl
      rw [Real.log_exp] at hy
      linarith
  have hroot := Real.rpow_le_rpow (m₀_nonneg hX hf) hcost (by positivity : 0 ≤ 1/E)
  rw [Real.mul_rpow hT.le (by linarith : 0 ≤ height (U s X f) ^ E),
    one_div, Real.rpow_rpow_inv (by linarith : 0 ≤ height (U s X f)) he.ne'] at hroot
  have hh : (T ^ (1/E))⁻¹ * m₀ X f ^ (1/E) ≤ height (U s X f) := by
    rw [inv_mul_le_iff₀ ht, one_div]
    exact hroot
  rw [← Real.exp_add, ← Real.log_le_iff_le_exp hu]
  unfold height at hh
  linarith

end OGPWindow
