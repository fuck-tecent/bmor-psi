import Conjectures.Goldbach.Ogp02GowersShort.Tighten

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {G : Type}

def aligned (L : List (ℕ × G)) (P : ℕ → Prop) (f : ℕ → ℝ) (a : ℕ) : Prop :=
  Good L P a ∧ ∃ r : ℤ, walk L f a = r

theorem squeeze {l A : ℕ} {D e ψ : ℝ} (f : ℕ → ℝ) (j : ℕ → ℤ) (P : ℕ → Prop)
    (hd : 16 ≤ D) (hl : (l:ℝ) ≤ D) (hm : (2:ℝ)^l ≤ D)
    (hA : D^rankCost l ≤ A) (he : 0 ≤ e) (he' : (smallScale l A)^6 * e < 1/2)
    (hb : ∀ a : ℕ, P a → a.Prime ∧ A ≤ a ∧ a < 2*A)
    (hc : ∀ b : ℕ, P b → |f b - ((j b:ℝ) / b + ψ * recip b)| ≤ e)
    (L : List (ℕ × G)) (hL : L.length = l) (hs : steps A D false L)
    (h₁ : many A D (aligned L P f))
    (M : List (ℕ × G)) (hM : M.length = l) (hw : steps A D true M)
    (h₂ : ∃ a, aligned M P f a) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ D^rankCost l ∧
      many A D (fun a => P a ∧ near (q * f a) ((D^rankCost l)^4 * e)) := by
  let R := D^rankCost l
  let J := smallScale l A
  obtain ⟨hk₁,hk₂,hk₃,hk₄⟩ := rank_facts (l:=l) hd
  have hR : 2 ≤ R := le_trans (by linarith) hk₄
  have hR' : 0 < R := by linarith
  have ha : (2:ℝ) ≤ A := hR.trans hA
  have ha' : 0 < A := by exact_mod_cast (show (0:ℝ) < A by linarith)
  have hd₀ : 0 < D := by linarith
  obtain ⟨hJ,hAJ,hB,hC,hU⟩ := scale_facts (l:=l) ha
  have hJ' : 0 < J := lt_of_lt_of_le zero_lt_one hJ
  have hRJ : R ≤ J := hA.trans hAJ
  have hM' : (2:ℝ)^l ≤ J := hm.trans (hk₄.trans hRJ)
  have hden (S : List (ℕ × G)) (hS : S.length = l) (a : ℕ) (h : Good S P a) :
      (denD S a:ℝ) ≤ J := by
    have h' := denD_bound S (hb _ h.top).2.2.le
    rw [hS] at h'
    exact le_trans (by exact_mod_cast h') hB
  let E := J * (2^l * e)
  have hn (a : ℕ) (h : aligned L P f a) :
      near ((((numPoly L).eval (a:ℤ) : ℤ):ℝ) * ψ) E := by
    have h' := near_num (hb a h.1.origin).1.pos j (h.1.mono hc) h.2
    rw [hL] at h'
    exact h'.mono (mul_le_mul_of_nonneg_right (hden L hL a h.1) (by positivity))
  have hp : numPoly L ≠ 0 := num_nonzero L (fun u h => (hs u h).1)
  have ht : tame (numPoly L) (D^4) (2^l) := by
    have h' := num_tame L hd (by rwa [hL]) (fun u h => by simpa using (hs u h).2.2)
    rwa [hL] at h'
  have hdeg : (numPoly L).natDegree ≤ 2^l := by
    rw [← hL]
    exact (poly_degree L).2
  have hd₄ : 16 ≤ D^4 := hd.trans (le_self_pow₀ (by linarith) (by norm_num))
  obtain ⟨q,hq,hqR,p,hp'⟩ := poly_return hd₄ (hk₁.trans hA) (Nat.one_le_pow _ _ (by decide)) hp hdeg ht
    (h₁.weaken hd₀ (le_self_pow₀ (by linarith) (by norm_num)) (fun _ h => h))
    (fun a h => (hb a h.1.origin).2) (by unfold E; positivity) hn
  have hq' : (q:ℝ) ≤ R := hqR.trans hk₂
  have hψ : |q*ψ-p| ≤ (A:ℝ)*R*(q*(2^l*e)) := by
    obtain ⟨a,h⟩ := h₂
    have hpos := (hb a h.1.origin).1.pos
    have htop := (hb _ h.1.top).2.2.le
    have hr := recip_wide hw (by linarith) hpos ha' htop (show (2*D)^(M.length+1) ≤ R by
      rw [hM]; exact hk₃)
    have hs' : |(((numPoly M).eval (a:ℤ) : ℤ):ℝ)| * |q*ψ-p| < 1/2 := by
      have h₀ := num_eval_bound M htop
      rw [hM] at h₀
      have hleft := h₀.trans hC
      have hmid : |q*ψ-p| ≤ J * (J * (J * e)) := by
        refine hp'.trans ?_
        unfold E
        exact mul_le_mul hU (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hM' he) hJ'.le) (by positivity) hJ'.le
      refine lt_of_le_of_lt (mul_le_mul hleft hmid (abs_nonneg _) hJ'.le) ?_
      refine lt_of_le_of_lt (b:=J^6 * e) ?_ he'
      rw [show J * (J * (J * (J*e))) = J^4*e by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hJ (by decide)) he
    have h' := sharpen (q:=q) (p:=p) hpos hR'.le hr hs'
      (near_num hpos j (h.1.mono hc) h.2)
    rwa [hM] at h'
  refine ⟨q,hq,hq',h₁.weaken hd₀ le_rfl ?_⟩
  intro a h
  obtain ⟨hprim,ha₁,_⟩ := hb a h.1.origin
  refine ⟨h.1.origin,?_⟩
  refine prime_recover (L:=L) (f:=fun b => q * f b) (e:=R^4*e) hprim ha₁
    (fun u m => (hs u m).1)
    (h.1.mono fun b h => (hb b h).2.2) (fun b => (q:ℤ)*j b+p) ?_ ?_ ?_
  · exact h.1.mono fun b hg =>
      recenter ha' (hb b hg).2.1 hR he (hm.trans hk₄) hq' hψ (hc b hg)
  · obtain ⟨z,hz⟩ := h.2
    exact ⟨(q:ℤ)*z,by rw [walk_mul,hz,Int.cast_mul,Int.cast_natCast]⟩
  · rw [hL]
    have hbound : (denD L a:ℝ)*(2^l*(R^4*e)) ≤ J*(J*(J^4*e)) := by
      have := hden L hL a h.1
      gcongr
    refine hbound.trans_lt ?_
    rw [show J*(J*(J^4*e)) = J^6*e by ring]
    exact he'.trans (by norm_num)

end OGPWindow.High
