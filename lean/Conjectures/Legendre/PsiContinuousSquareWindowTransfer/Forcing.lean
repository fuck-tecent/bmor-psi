import Conjectures.Legendre.PsiContinuousSquareWindowTransfer.Mangoldt

noncomputable section
namespace WindowSieve
open Filter Real Finset ArithmeticFunction
open scoped Classical

def c : ℝ := 1/2048
def box (M n : ℕ) := Set.Icc ((n:ℝ)^2) ((n:ℝ)^2+c*M)
lemma cp : 0 < c := by unfold c; norm_num
lemma cle : c ≤ 1 := by unfold c; norm_num

lemma geometry {M n : ℕ} {x : ℝ} (hm : 4096 ≤ M) (hn : n ∈ E M) (hx : x ∈ box M n) :
    let A := n^2+2*n
    let B := ⌊x+2*√x⌋₊
    (M:ℝ) ≤ √x ∧ M ≤ A ∧ A ≤ B ∧ B ≤ (n+1)^2+2*(n+1) ∧ B ≤ M^4 ∧
      (B:ℝ)-A ≤ (M:ℝ)/512 := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp (memE.mp hn).1
  obtain ⟨hl,hu⟩ := hx
  unfold c at hu
  have hM : (4096:ℝ) ≤ M := by exact_mod_cast hm
  have hN : (M:ℝ) ≤ n := by exact_mod_cast h1
  have hnn := Nat.cast_nonneg (α := ℝ) n
  have hxl : (n:ℝ) ≤ √x := by
    have h := sqrt_le_sqrt hl
    rwa [sqrt_sq hnn] at h
  have hxh : √x ≤ n+1 := by
    have h := sqrt_le_sqrt (show x ≤ ((n:ℝ)+1)^2 by nlinarith)
    rwa [sqrt_sq (by positivity)] at h
  let A := n^2+2*n
  let B := ⌊x+2*√x⌋₊
  have he : (A:ℝ) = (n:ℝ)^2 + 2*(n:ℝ) := by unfold A;push_cast;ring
  have he1 : A ≤ B := Nat.le_floor (by linarith)
  have he2 : (B:ℝ) ≤ x+2*√x := Nat.floor_le (by nlinarith)
  have he3 : (B:ℝ)-A ≤ (M:ℝ)/512 := by linarith
  have he4 : B ≤ (n+1)^2+2*(n+1) := by
    have hh : (B:ℝ) ≤ ((n:ℝ)+1)^2+2*((n:ℝ)+1) := by nlinarith
    exact_mod_cast hh
  refine ⟨hN.trans hxl,by change M ≤ n^2+2*n;omega,he1,he4,?_,he3⟩
  have hsq : (n+2)^2 ≤ (M^2)^2 := Nat.pow_le_pow_left (by nlinarith) _
  rw [← pow_mul] at hsq
  exact le_trans he4 (le_trans (by nlinarith : (n+1)^2+2*(n+1) ≤ (n+2)^2) hsq)

lemma pointwise (h : Pollution) : ∀ᶠ M : ℕ in atTop,
    ∀ n ∈ E M, ∀ x ∈ box M n, (M:ℝ) ≤ |deficit x| := by
  filter_upwards [short,leakBound h,eventually_ge_atTop 4096] with M h1 h2 hm
  intro n hn x hx
  obtain ⟨hn1,hn2⟩ := mem_Ico.mp (memE.mp hn).1
  obtain ⟨hs,ha,hb,hc,hd,he⟩ := geometry hm hn hx
  have hu := h1 _ _ ha hb hd
  have hl := h2 n hn1 hn2.le
  have hr := h2 (n+1) (by omega) hn2
  have ht := subtotal hx.1 hn hc rfl
  have h3 := vonMangoldt_nonneg (n := n^2)
  refine le_trans ?_ (neg_le_abs (deficit x))
  unfold deficit
  linarith only [hs,hu,hl,hr,ht,he,h3,Nat.cast_nonneg (α := ℝ) M]

end WindowSieve
