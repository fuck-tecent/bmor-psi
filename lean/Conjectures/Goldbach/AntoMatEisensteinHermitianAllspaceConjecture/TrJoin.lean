import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrPnt
import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrSmCut
import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrFin
import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrSmAbel

namespace Tr
open Finset
open Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness

noncomputable section

def primeWeight (W b M i : ℕ) : ℝ :=
  if (W*i+b).Prime ∧ Real.sqrt (M:ℝ) < ((W*i+b:ℕ):ℝ)
    then (W.totient:ℝ)/W * ArithmeticFunction.vonMangoldt (W*i+b) else 0

def weightG (W b M : ℕ) [NeZero M] : G M → ℝ := fun x => primeWeight W b M x.val

theorem Fdiff {M : ℕ} [NeZero M] (f : ℕ → ℝ) (r : ZMod M) :
    F (fun x => f x.val) r - F (fun _ => 1) r =
    (∑ i ∈ range M, ((f i - 1 : ℝ) : ℂ) * ch r (i : ZMod M)) / (M:ℂ) := by
  unfold F C
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  symm
  refine sum_bij (fun i _ => (i : G M)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro i hi j hj he
    have hv := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)] at hv
  · exact fun x _ => ⟨x.val,mem_range.mpr x.val_lt,ZMod.natCast_zmod_val x⟩
  · intro i hi
    simp only [ZMod.val_natCast_of_lt (mem_range.mp hi), Complex.ofReal_sub, sub_mul]

def Approx (K M : ℕ) [NeZero M] (r : ZMod M) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ K ∧ ∃ h : ℤ, h.natAbs ≤ K ∧ (k : ZMod M) * r = (h : ZMod M)

def Uniform (W b K M : ℕ) (η : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ K → ∀ n : ℕ, n ≤ M → ∀ j : ℕ, j < k →
    |∑ i ∈ (range n).filter (fun i => i % k = j), (primeWeight W b M i - 1)| ≤ η * (M:ℝ)

theorem fourierDelta {W b K M : ℕ} [NeZero M] {ε : ℝ} (hε : 0 < ε)
    (hK : K ≤ M) (hU : Uniform W b K M (ε / (1+K+2*Real.pi*K))) (r : ZMod M)
    (hr : Approx K M r) : ‖F (weightG W b M) r - F (fun _ => 1) r‖ ≤ ε := by
  obtain ⟨k,hk,hk',h,hh,e⟩ := hr
  let D : ℝ := 1+K+2*Real.pi*K
  have hD : 0 < D := by unfold D; positivity
  have hm : 0 < (M:ℝ) := by exact_mod_cast (NeZero.pos M)
  unfold weightG
  rw [Fdiff,norm_div,Complex.norm_natCast,div_le_iff₀ hm]
  refine (sum_bound hk (hk'.trans hK) r h e (fun i => primeWeight W b M i - 1)
    (ε/D*M) (by positivity) (hU k hk hk')).trans ?_
  have hle : (k:ℝ) + 2*Real.pi*(h.natAbs:ℝ) ≤ D := by
    unfold D
    have h1 : (k:ℝ) ≤ 1+K := by
      have : (k:ℝ) ≤ K := by exact_mod_cast hk'
      linarith
    gcongr
  calc
    _ ≤ (ε/D*M) * D := by gcongr
    _ = ε*M := by field_simp

end
end Tr
namespace Tr
open Filter Finset
open Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness

theorem residue_uniform {W b K : ℕ} (hW : 1 ≤ W) (hb : 1 ≤ b) (hb' : b < W)
    (hc : b.Coprime W) (hw : ∀ p : ℕ, p.Prime → p ≤ K → p ∣ W)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ M : ℕ in atTop, Uniform W b K M η := by
  have hlim : ∀ᶠ M : ℕ in atTop, ∀ k ∈ Icc 1 K, ∀ j ∈ range k,
      ∀ m ≤ M, |∑ t ∈ range m, (TrPrime.weight W b (k*t+j) - 1)| ≤ η/2 * (M:ℝ) := by
    apply (eventually_all_finset _).mpr
    intro k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    apply (eventually_all_finset _).mpr
    intro j hj
    exact TrPrime.uniform (TrPrime.wlim hW hb hb' hc h1 (mem_range.mp hj)
      (fun p hp h => hw p hp (h.trans h2))) (by positivity)
  filter_upwards [hlim, cutsmall hW hb hb' (half_pos hη)] with M hm hcut
  intro k hk hk' n hn j hj
  let s := (range n).filter (fun i => i % k = j)
  have hsub : s ⊆ range M := (filter_subset _ _).trans (range_mono hn)
  have h₁ : |∑ i ∈ s, (primeWeight W b M i - TrPrime.weight W b i)| ≤ η/2 * M := by
    simpa only [primeWeight,TrPrime.weight,TrPrime.θ,mul_ite,mul_zero] using hcut s hsub
  have h₂ : |∑ i ∈ s, (TrPrime.weight W b i - 1)| ≤ η/2 * M := by
    obtain ⟨m,hmm,e⟩ := TrPrime.residue (n:=n) hj (fun i => TrPrime.weight W b i - 1)
    unfold s
    rw [e]
    exact hm k (mem_Icc.mpr ⟨hk,hk'⟩) j (mem_range.mpr hj) m (hmm.trans hn)
  have hx := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [← sum_add_distrib] at hx
  simp only [sub_add_sub_cancel] at hx
  exact hx.trans (le_of_eq (by ring))

theorem low_frequency {W b K : ℕ} (hW : 1 ≤ W) (hb : 1 ≤ b) (hb' : b < W)
    (hc : b.Coprime W) (hw : ∀ p : ℕ, p.Prime → p ≤ K → p ∣ W) (hK : 1 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, ∀ [NeZero M], N ≤ M →
      (∀ r : ZMod M, r ≠ 0 → Approx K M r → ‖F (weightG W b M) (-r)‖ ≤ ε) ∧
      1/2 ≤ E (weightG W b M) := by
  let ξ : ℝ := min ε (1/2)
  have hξ : 0 < ξ := lt_min hε (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (residue_uniform hW hb hb' hc hw (show 0 < ξ/(1+K+2*Real.pi*K) by positivity))
  refine ⟨N+K,?_⟩
  intro M inst hm
  have hF := fourierDelta hξ (show K ≤ M by omega) (hN M (by omega))
  constructor
  · intro r hr h
    obtain ⟨k,hk,hk',i,hi,e⟩ := h
    have hneg : Approx K M (-r) := ⟨k,hk,hk',-i,by simpa using hi,by rw [mul_neg,e,Int.cast_neg]⟩
    have hs := hF _ hneg
    rw [Fone, ite_eq_right (neg_ne_zero.mpr hr),sub_zero] at hs
    exact hs.trans (min_le_left _ _)
  · have hz : Approx K M 0 := ⟨1,by decide,hK,0,by simp,by simp⟩
    have hs := (hF _ hz).trans (min_le_right _ _)
    rw [Fone, ite_eq_left rfl,Fzero,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_le] at hs
    linarith

end Tr
