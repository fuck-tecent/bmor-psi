import Conjectures.TriangleLogSaving.Lc3.Tuple
import Conjectures.TriangleLogSaving.Lc3.AggFreq
import Conjectures.TriangleLogSaving.Lc3.GridEst
import Conjectures.TriangleLogSaving.Lc3.SumErr

noncomputable section
namespace LC3
open Finset
open scoped Classical

lemma agg_sub (N : ℕ) (Y : ℝ) (a b : ℕ → ℂ) :
    agg N Y (fun n => a n - b n) = agg N Y a - agg N Y b := by
  simp only [agg,sum_sub_distrib,sub_div]

lemma power44 {N : ℕ} (hN : 100≤N) {Y : ℝ} (hY : (N:ℝ)^((23:ℝ)/1000) ≤ Y) :
    (N:ℝ) ≤ Y^44 := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hY 44)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (N:ℝ))]
  exact Real.self_le_rpow_of_one_le hn (by norm_num)

lemma reorder (a b c d u v w x : ℝ) :
    b+(c+d+u*(v*w*x)+a) = a+b+c+d+u*v*w*x := by ring

theorem combined (N D T : ℕ) (hN : 100≤N) (ht : 1≤T) (hq : 200*T ≤ N)
    (d : ℝ) (hd : 0<d) (hle : d≤1/(1000*Real.log N))
    (hδ : 400*(N:ℝ)*d*Real.log N ≤ D)
    (Y : ℝ) (hY : (N:ℝ)^((23:ℝ)/1000) ≤ Y) (hy : 2 ≤ (N:ℝ)^((23:ℝ)/1000))
    (χ : DirichletCharacter ℂ 73) (A : ℝ) (ha : 1≤A)
    (hp : ∀ t : ℝ, |t| ≤ N → ‖∑ p ∈ primes N Y, amp χ t p‖ ≤ A)
    (a : ℕ → ℂ) (han : ∀ n, ‖a n‖ ≤ 1)
    (hs : ∀ n ∉ Icc (N/2) N, a n=0)
    (U W : Finset ℕ)
    (hgood : ∀ n ∈ Icc 2 (2*N), Y < (n.minFac:ℝ) → n ∉ U → n ∉ W →
      ∀ m : ℕ, Nat.dist n m ≤ D → a n = a m) :
    let z := (N:ℝ)
    let Q := 200*T
    let e := 1/(1000*Real.log z)
    ‖∑ n ∈ rough N Y, χ (n : ZMod 73) * a n‖ ≤
      129*Real.sqrt Q*Real.sqrt z*A^43 + 2*z/(z^((23:ℝ)/1000)) +
      3*((U.card:ℝ)+W.card) + (2*z)*(4*D/z + 600*(1/(T*d))^398) +
      z^43*Real.sqrt z*200*(1/(T*e))^398 := by
  intro z Q e
  obtain ⟨c,hc,hc'⟩ := grid_est N D T hN ht d hd hle hδ a han hs
  have hn : 4 ≤ N := by omega
  have hp' := agg_freq N Q Y χ c A hn (hy.trans hY) hq ha hc hp
  let f := fun n : ℕ => χ (n : ZMod 73) * a n
  let g := liftF N χ (spec N Q c)
  have hr : ‖(∑ n ∈ rough N Y, f n) - agg N Y f‖ ≤
      2*z/(z^((23:ℝ)/1000)) := by
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*z)
      (by linarith only [hy] : 0 < (N:ℝ)^((23:ℝ)/1000)) hY)
    apply tuple_err N Y hn (hy.trans hY) (power44 hN hY) f
    · intro n hn'
      simp [f,hs n hn']
    · intro n
      rw [show f n=χ (n:ZMod 73)*a n from rfl,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (han n)
  have he : ‖agg N Y f - agg N Y g‖ ≤ 3*((U.card:ℝ)+W.card) +
      (2*z)*(4*D/z + 600*(1/(T*d))^398) + z^43*(Real.sqrt z*200*(1/(T*e))^398) := by
    rw [← agg_sub]
    refine (agg_norm N Y _ (hy.trans hY) hn).trans ?_
    refine sum_err N Y U W (fun n => ‖f n - g n‖) _ _
      (by positivity) (by positivity) ?_
    intro n ho
    obtain ⟨hi,hp''⟩ := mem_filter.mp ho
    obtain ⟨hinner,houter⟩ := hc' χ n hi
    refine ⟨fun h => ⟨(hinner h).1, fun hu hw => (hinner h).2 ?_⟩,houter⟩
    exact hgood n (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,h.2⟩) hp'' hu hw
  change ‖∑ n ∈ rough N Y, f n‖ ≤ _
  change ‖agg N Y g‖ ≤ 129*Real.sqrt Q*Real.sqrt z*A^43 at hp'
  have t := norm_le_norm_sub_add (∑ n ∈ rough N Y, f n) (agg N Y f)
  have tt := norm_le_norm_sub_add (agg N Y f) (agg N Y g)
  have h := t.trans (add_le_add hr (tt.trans (add_le_add he hp')))
  exact h.trans_eq (reorder _ _ _ _ _ _ _ _)

end LC3
end
