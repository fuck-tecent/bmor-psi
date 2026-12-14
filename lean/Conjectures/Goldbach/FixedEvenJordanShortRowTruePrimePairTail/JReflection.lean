import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JMain
open Real Finset RootPrime
open scoped Classical
noncomputable section
namespace JT
open JordanPeel (N a S)
variable {x k n b : ℕ} {s : ℝ} {p : Fin k → ℕ} {U : Finset ℕ}

lemma H_lower (n : ℕ) : 1 ≤ H n := one_le_prod₀ fun l _ => le_add_of_nonneg_right (by positivity)

def cR := 4*cM+384
lemma cR_pos : 0<cR := by unfold cR cM; positivity

lemma err_price {X B L Z m v : ℝ} (hx : 16≤X) (hb : 0<B) (hu : B≤√X)
    (hl : 0<L) (hz : 1≤Z) (hm : 0 ≤ m) (hh : v≤2*X/B) (_hv : 0≤v) :
    v*(2*(m/L*Z))+384*√X/L ≤ (4*m+384)*(X/B)/L*Z := by
  have h0 : 0<X := by linarith
  have he : √X ≤ X/B := by
    rw [le_div_iff₀ hb]
    exact (mul_le_mul_of_nonneg_left hu (sqrt_nonneg X)).trans_eq (mul_self_sqrt h0.le)
  have hz0 := zero_le_one.trans hz
  have h1 := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*(m/L*Z))
  have h2 : 384*√X/L ≤ 384*(X/B)/L*Z :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hl.le).trans
      (le_mul_of_one_le_right (by positivity) hz)
  apply (add_le_add h1 h2).trans_eq
  ring

lemma reflection (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hk : 1≤k) (hk' : k≤2) (hn : diffs p n)
    (hp : ∀ i, (p i).Prime) (hb : 0<b) (hu : (b:ℝ)≤√x)
    (hr : ∀ r∈U, 1≤r ∧ b*r≤x ∧ ∀ i, p i*r≤x ∧ (N x-p i*r).Prime) :
    (∑ r∈U,mark x s r) ≤ cR*((x:ℝ)/b)/(log x)^(k+1) * (s*S x^k*H n) := by
  have hx0 : (0:ℝ)<x := by linarith
  have hl := log_pos (show 1<(x:ℝ) by linarith)
  have hy := scale_pos hx
  have hb0 : (0:ℝ)<b := Nat.cast_pos.mpr hb
  have hU : U⊆Ico 0 (⌊(x:ℝ)/b⌋₊+1) := by
    intro r h
    refine mem_Ico.mpr ⟨Nat.zero_le _, Nat.lt_succ_of_le (Nat.le_floor ?_)⟩
    rw [le_div_iff₀ hb0,mul_comm]
    exact_mod_cast (hr _ h).2.1
  have hM : ((⌊(x:ℝ)/b⌋₊+1:ℕ):ℝ) ≤ 2*x/b := by
    have hu' : (b:ℝ)≤x := hu.trans (by nlinarith [sq_sqrt hx0.le,sqrt_nonneg (x:ℝ)])
    push_cast
    apply le_trans (add_le_add_left (Nat.floor_le (by positivity : (0:ℝ)≤x/b)) 1)
    field_simp
    linarith
  have h1 : ∀ l ∈ band x p, ∀ i, ¬l∣p i := by
    intro l h i hd
    have he := (Nat.prime_dvd_prime_iff_eq (valid_band x p l h).1 (hp i)).mp hd
    exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,mem_univ _,he.symm⟩)
  have h2 : ∀ r∈U, ∀ l ∈ band x p, ∀ i, ¬Nat.ModEq l (p i*r) (N x) := by
    intro r h l ht i
    obtain ⟨hv,hm⟩ := (hr r h).2.2 i
    have hu' : x≤N x-p i*r := by unfold N; omega
    exact avoid (band_sub x p ht) hx hm
      ((by linarith : (x:ℝ)/4<x).trans_le (Nat.cast_le.mpr hu')) (by unfold N; omega)
  have hl' : 0 < (log x)^(k+1) := by positivity
  have he := sieve hy (band_sub x p) hk hk' (fun l _ => alpha_ok hx hs l) h1 hU h2
  have hm := main_price hx hs hk hk' hn
  have ha := scale_err hx (k+1) (by omega) (by omega)
  have ht : 1 ≤ s*S x^k*H n := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ (JordanPeel.series _))) (H_lower _)
  apply le_trans (sum_le_sum fun r h => test_mark hx hs (valid_band x p) (hr _ h).1)
  apply he.trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (by norm_num : (0:ℝ)≤2)) (Nat.cast_nonneg _)) ha)
  rw [show cM*s/(log x)^(k+1)*S x^k*H n = cM/(log x)^(k+1)*(s*S x^k*H n) by ring]
  exact err_price hx hb0 hu hl' ht (by unfold cM; positivity) hM (Nat.cast_nonneg _)

end JT
