import Mathlib
import Conjectures.Erdos.P1011.VendorShearer
import Conjectures.Erdos.P1011.VendorMolloy
import Conjectures.Erdos.P1011.FinalPart0A
import Conjectures.Erdos.P1011.FinalPart0B

section
namespace ProofMesh.Node_p1011_pm_high_rich_walk_slack_20261209_v1
private abbrev proofMeshFrozenType : Prop :=
  (
    ∃ r : ℚ, (1 / 2 : ℚ) < r ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
          ∀ (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
            2 * k ≤ m → G.CliqueFree 3 → ¬ G.Colorable k →
            (∀ v : Fin m, k ≤ (G.neighborSet v).ncard) →
            (∃ v, (fun v : Fin m => (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤
            ((Finset.univ.filter (fun u => G.Adj v u)).card : ℝ)) v) →
            (∀ v, (fun v : Fin m => (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤
            ((Finset.univ.filter (fun u => G.Adj v u)).card : ℝ)) v → ¬ (fun v : Fin m =>
            let U := Finset.univ.filter (fun u => G.Adj v u)
            let W := Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
            let t := fun w => (U.filter (fun u => G.Adj u w)).card
            ((∑ w ∈ W, t w * (t w - 1) : ℕ) : ℝ) ≤
              (3 / 4 : ℝ) * ((k : ℝ) * (U.card : ℝ))) v) →
            ((r : ℝ) - ε) * (k : ℝ)^2 * Real.log (k : ℝ) ≤ (m : ℝ)
  )
section ProofMeshHelpers
section PM1011FinalPart1
open Filter

namespace P1011Caller

def Bad (k n : ℕ) : Prop :=
   ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ ¬ G.Colorable k

theorem bad_mono {i k n : ℕ} (h : i ≤ k) : Bad k n → Bad i n := by
  rintro ⟨G, hcl, hn⟩
  exact ⟨G, hcl, fun hi => hn (hi.mono h)⟩

theorem all_bad_of_frequent (h : ∃ᶠ k : ℕ in atTop, ∃ n : ℕ, Bad k n) :
    ∀ k : ℕ, ∃ n : ℕ, Bad k n := by
  intro k
  obtain ⟨i, ⟨n, hn⟩, hi⟩ := (h.and_eventually (eventually_ge_atTop k)).exists
  exact ⟨n, bad_mono hi hn⟩

noncomputable def minBadOrder (h : ∀ k, ∃ n, Bad k n) (k : ℕ) : ℕ := by
  classical
  exact Nat.find (h k)

theorem minBadOrder_spec (h : ∀ k, ∃ n, Bad k n) (k : ℕ) :
    Bad k (minBadOrder h k) := by
  classical
  exact Nat.find_spec (h k)

theorem minBadOrder_le (h : ∀ k, ∃ n, Bad k n) {k n : ℕ} (hn : Bad k n) :
    minBadOrder h k ≤ n := by
  classical
  exact Nat.find_min' (h k) hn

theorem bad_reindex {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (htri : G.CliqueFree 3) (hbad : ¬ G.Colorable k) :
    Bad k (Fintype.card V) := by
  let e := (Fintype.equivFin V).symm
  let i := SimpleGraph.Iso.comap e G
  refine ⟨G.comap e, htri.comap ⟨i.toCopy⟩, ?_⟩
  rintro ⟨C⟩
  exact hbad ⟨C.comp i.symm.toHom⟩

theorem color_neighbor_compl_extend {V : Type*} (G : SimpleGraph V)
    (htri : G.CliqueFree 3) (v : V) {k : ℕ}
    (hC : (G.induce (G.neighborSet v)ᶜ).Colorable k) :
    G.Colorable (k+1) := by
  classical
  obtain ⟨c⟩ := hC
  let f (u : V) : Fin k ⊕ Fin 1 :=
    if h : u ∈ (G.neighborSet v)ᶜ then Sum.inl (c ⟨u,h⟩) else Sum.inr 0
  refine ⟨SimpleGraph.Coloring.mk (fun u => finSumFinEquiv (f u)) ?_⟩
  intro a b hab he
  have he' := finSumFinEquiv.injective he
  by_cases ha : a ∈ (G.neighborSet v)ᶜ <;> by_cases hb : b ∈ (G.neighborSet v)ᶜ
  · exact c.valid (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) hab (by simpa only [f,dif_pos ha,dif_pos hb,Sum.inl.injEq] using he')
  · simp only [f,dif_pos ha,dif_neg hb,reduceCtorEq] at he'
  · simp only [f,dif_neg ha,dif_pos hb,reduceCtorEq] at he'
  · exact htri {v,a,b} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨not_not.mp ha,not_not.mp hb,hab⟩)

theorem minBadOrder_neighbor_bound (h : ∀ k, ∃ n, Bad k n)
    {k n : ℕ} [NeZero k] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (hbad : ¬ G.Colorable k) (v : Fin n) :
    minBadOrder h (k-1) + G.degree v ≤ n := by
  classical
  let A := (G.neighborSet v)ᶜ
  let I := G.induce A
  have hI : I.CliqueFree 3 :=
    (SimpleGraph.cliqueFree_induce_iff G A 3).2 (SimpleGraph.CliqueFree.cliqueFreeOn G htri)
  have hN : ¬ I.Colorable (k-1) := by
    intro hc
    apply hbad
    have he := color_neighbor_compl_extend G htri v hc
    exact he.mono (by have hk := NeZero.ne k; omega)
  have hL := minBadOrder_le h (bad_reindex I (k-1) hI hN)
  have hAcard : Fintype.card A = n - G.degree v := by
    change Fintype.card ((G.neighborSet v)ᶜ : Set (Fin n)) = _
    rw [Fintype.card_compl_set,
      G.card_neighborSet_eq_degree v, Fintype.card_fin]
  rw [hAcard] at hL
  have hp : G.degree v ≤ n := by simpa using (Finset.card_le_univ (s := G.neighborFinset v))
  omega

end P1011Caller
end PM1011FinalPart1

section PM1011FinalPart2
namespace P1011Caller

theorem colorable_of_reindex {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (h : (G.comap (Fintype.equivFin V).symm).Colorable k) : G.Colorable k := by
  let i := SimpleGraph.Iso.comap (Fintype.equivFin V).symm G
  obtain ⟨C⟩ := h
  exact ⟨C.comp i.symm.toHom⟩

theorem degree_reindex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : Fin (Fintype.card V)) :
    (G.comap (Fintype.equivFin V).symm).degree v =
      G.degree ((Fintype.equivFin V).symm v) := by
  let i := SimpleGraph.Iso.comap (Fintype.equivFin V).symm G
  exact (i.degree_eq v).symm

end P1011Caller
end PM1011FinalPart2

section PM1011FinalPart3
open Filter

namespace P1011Caller

theorem colorable_on_induced_of_size
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (W : Finset V)
    (g : ℕ) (htri : G.CliqueFree 3) (P : ℕ → Prop)
    (hW : P W.card)
    (h : ∀ n : ℕ, ∀ H : SimpleGraph (Fin n), H.CliqueFree 3 → P n → H.Colorable g) :
    (G.induce (W : Set V)).Colorable g := by
  classical
  let A := G.induce (W : Set V)
  let e := (Fintype.equivFin (W : Set V)).symm
  let i := SimpleGraph.Iso.comap e A
  have hA : A.CliqueFree 3 :=
    (SimpleGraph.cliqueFree_induce_iff G (W : Set V) 3).2 (SimpleGraph.CliqueFree.cliqueFreeOn G htri)
  have hP : P (Fintype.card (W : Set V)) := by simpa using hW
  exact colorable_of_reindex A g (h _ (A.comap e) (hA.comap ⟨i.toCopy⟩) hP)

theorem colorable_of_degree_threshold
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : ℕ) (P : ℕ → Prop) (htri : G.CliqueFree 3)
    (hV : ∀ v, P (G.degree v))
    (h : ∀ n : ℕ, ∀ H : SimpleGraph (Fin n), ∀ [DecidableRel H.Adj],
      H.CliqueFree 3 → (∀ v, P (H.degree v)) → H.Colorable g) : G.Colorable g := by
  classical
  let e := (Fintype.equivFin V).symm
  let i := SimpleGraph.Iso.comap e G
  exact colorable_of_reindex G g (h _ (G.comap e) (htri.comap ⟨i.toCopy⟩)
    (fun v => by rw [degree_reindex]; exact hV (e v)))

end P1011Caller
end PM1011FinalPart3

section PM1011FinalPart4
open Filter
open scoped Topology

namespace P1011Caller

noncomputable section

def beta : ℝ := 1 / 10000
def eta : ℝ := 1 / 1000
def sigma : ℝ := 1 / 10000000
def D (k : ℕ) : ℝ := (1+sigma)*(k:ℝ)*Real.log (k:ℝ)
def q1 (k : ℕ) : ℝ := (1-(101/100:ℝ)*beta)*D k
def T (k : ℕ) : ℕ := ⌊beta*(k:ℝ)⌋₊

theorem good_palettes_eventually
    (hMolloy : ∃ d0 : ℕ, ∀ {V : Type} [Fintype V]
       (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
       d0 ≤ d → G.CliqueFree 3 → (∀ v, G.degree v ≤ d) →
       G.Colorable ⌈(1+sigma)*(d:ℝ)/Real.log (d:ℝ)⌉₊) :
    ∀ᶠ k : ℕ in atTop,
     ∀ (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      G.CliqueFree 3 → (∀ v, (G.degree v:ℝ) ≤ q1 k) →
      G.Colorable ⌈(1-(1007/1000:ℝ)*beta)*(k:ℝ)⌉₊ := by
  obtain ⟨d0, hM⟩ := hMolloy
  have hlog : ∀ᶠ k : ℕ in atTop, 2 ≤ Real.log (k:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop d0, eventually_ge_atTop (1:ℕ), hlog] with k hk h1 hl
  intro m G _ htri hdeg
  let d := ⌊q1 k⌋₊
  have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkq : (k:ℝ) ≤ q1 k := by
    unfold q1 D sigma beta
    nlinarith only [mul_le_mul_of_nonneg_left hl hkpos.le]
  have hkd : k ≤ d := Nat.le_floor hkq
  have hdc : (d:ℝ) ≤ q1 k := Nat.floor_le (le_trans hkpos.le hkq)
  have hlogd : Real.log (k:ℝ) ≤ Real.log (d:ℝ) :=
    Real.log_le_log hkpos (by exact_mod_cast hkd)
  have hlpos : 0 < Real.log (d:ℝ) := by linarith
  have hh := hM G d (hk.trans hkd) htri (fun v => Nat.le_floor (hdeg v))
  apply hh.mono
  apply Nat.ceil_mono
  have hn : (1+sigma)*q1 k ≤
      (1-(1007/1000:ℝ)*beta)*(k:ℝ)*Real.log (k:ℝ) := by
    unfold q1 D sigma beta
    have hp : 0 ≤ (k:ℝ)*Real.log (k:ℝ) := mul_nonneg hkpos.le (by linarith)
    nlinarith only [hp]
  apply (div_le_iff₀ hlpos).2
  calc
    _ ≤ (1+sigma)*q1 k := mul_le_mul_of_nonneg_left hdc (by norm_num [sigma])
    _ ≤ (1-(1007/1000:ℝ)*beta)*(k:ℝ)*Real.log (k:ℝ) := hn
    _ ≤ _ := mul_le_mul_of_nonneg_left hlogd (mul_nonneg (by norm_num [beta]) hkpos.le)

theorem palette_total (k : ℕ) (hk : 10000000 ≤ k) :
    T k + ⌈(4/1000:ℝ)*beta*(k:ℝ)⌉₊ +
        ⌈(1-(1007/1000:ℝ)*beta)*(k:ℝ)⌉₊ ≤ k := by
  have hkR : (10000000:ℝ) ≤ k := by exact_mod_cast hk
  have hT : (T k:ℝ) ≤ beta*(k:ℝ) := Nat.floor_le (by unfold beta; positivity)
  have hB : ((⌈(4/1000:ℝ)*beta*(k:ℝ)⌉₊ : ℕ):ℝ) <
      (4/1000:ℝ)*beta*(k:ℝ)+1 := Nat.ceil_lt_add_one (by unfold beta; positivity)
  have hG : ((⌈(1-(1007/1000:ℝ)*beta)*(k:ℝ)⌉₊ : ℕ):ℝ) <
      (1-(1007/1000:ℝ)*beta)*(k:ℝ)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by norm_num [beta]) (Nat.cast_nonneg _))
  have hR : (T k:ℝ) + ((⌈(4/1000:ℝ)*beta*(k:ℝ)⌉₊ : ℕ):ℝ) +
      ((⌈(1-(1007/1000:ℝ)*beta)*(k:ℝ)⌉₊ : ℕ):ℝ) ≤ (k:ℝ) := by
    unfold beta at hT hB hG
    unfold beta
    linarith
  exact_mod_cast hR

def q0 (k : ℕ) : ℝ := (1-eta)*D k
def rate (s : ℝ) (k : ℕ) : ℝ := ((102/100:ℝ)*s)/(k:ℝ)
def alpha (C : ℝ) (k : ℕ) : ℝ := C/(k:ℝ)
def xi (k : ℕ) : ℝ := (104/100:ℝ)/(k:ℝ)

theorem gains (k : ℕ) (s C : ℝ) (hs : 0 ≤ s) (hC : 2*s ≤ C) :
    rate s k ≤ (1-eta)*alpha C k ∧
    rate s k ≤ (1-eta)*((99/100:ℝ)*s*xi k) := by
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  unfold rate alpha xi eta
  constructor
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hk
  · rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hk

theorem final_potential_budget
    (s ζ : ℝ) (hs : 0 ≤ s)
    (hcold : Real.exp (-s*(eta-(101/100:ℝ)*beta))/eta ≤ ζ)
    (hhot : 2*Real.exp (-(1/100:ℝ)*beta*s) ≤ ζ) :
    ∀ᶠ k : ℕ in atTop, ∀ m P : ℝ, 0 ≤ m → P ≤ m →
      max (m*Real.exp (s*(q0 k/D k-1))/eta)
        (Real.exp (-(rate s k*(T k:ℝ)))*P) ≤
        (ζ*m)*Real.exp (s*(q1 k/D k-1)) := by
  have hlog : ∀ᶠ k : ℕ in atTop, 2 ≤ Real.log (k:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_ge ((102/100:ℝ)*s/Real.log 2)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1:ℕ), hlog] with k hk h1 hl
  intro m P hm hP
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hD : 0 < D k := by
    unfold D sigma
    exact mul_pos (mul_pos (by norm_num) hkR) (by linarith)
  have hq0 : q0 k / D k - 1 = -eta := by
    unfold q0
    field_simp [hD.ne']
    ring
  have hq1 : q1 k / D k - 1 = -(101/100:ℝ)*beta := by
    unfold q1
    field_simp [hD.ne']
    ring
  rw [hq0, hq1]
  apply max_le
  · have hf : Real.exp (s * -eta) =
        Real.exp (-s*(eta-(101/100:ℝ)*beta))*Real.exp (s*(-(101/100:ℝ)*beta)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hf]
    calc
      _ = (Real.exp (-s*(eta-(101/100:ℝ)*beta))/eta) *
            (m*Real.exp (s*(-(101/100:ℝ)*beta))) := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hcold (mul_nonneg hm (Real.exp_pos (s*(-(101/100:ℝ)*beta))).le)
        nlinarith only [h]
  · have hN' : (102/100:ℝ)*s/Real.log 2 ≤ (k:ℝ) :=
      hN.trans (by exact_mod_cast hk)
    have herr : rate s k ≤ Real.log 2 := by
      unfold rate
      apply (div_le_iff₀ hkR).2
      have hh := (div_le_iff₀ h2).1 hN'
      simpa [mul_comm] using hh
    have hT : beta*(k:ℝ) ≤ (T k:ℝ)+1 := (Nat.lt_floor_add_one _).le
    have hr : 0 ≤ rate s k := div_nonneg (by positivity) hkR.le
    have hstep := mul_le_mul_of_nonneg_left hT hr
    have hc : rate s k * (beta*(k:ℝ)) = (102/100:ℝ)*s*beta := by
      unfold rate
      field_simp
    rw [hc] at hstep
    have he : -(rate s k*(T k:ℝ))+(101/100:ℝ)*beta*s ≤
        -(1/100:ℝ)*beta*s + Real.log 2 := by
      rw [mul_add, mul_one] at hstep
      nlinarith only [hstep,herr]
    have heF := Real.exp_le_exp.mpr he
    have heR : Real.exp (-(1/100:ℝ)*beta*s + Real.log 2) =
        Real.exp (-(1/100:ℝ)*beta*s)*2 := by
      rw [Real.exp_add, Real.exp_log (by norm_num : 0<(2:ℝ))]
    rw [heR] at heF
    have hf : Real.exp (-(rate s k*(T k:ℝ))) =
        Real.exp (-(rate s k*(T k:ℝ))+(101/100:ℝ)*beta*s) *
          Real.exp (s*(-(101/100:ℝ)*beta)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ Real.exp (-(rate s k*(T k:ℝ)))*m :=
        mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
      _ = Real.exp (-(rate s k*(T k:ℝ))+(101/100:ℝ)*beta*s) *
            (m*Real.exp (s*(-(101/100:ℝ)*beta))) := by rw [hf]; ring
      _ ≤ _ := by
        have h' : Real.exp (-(rate s k*(T k:ℝ))+(101/100:ℝ)*beta*s) ≤ ζ :=
          heF.trans (by simpa only [mul_comm] using hhot)
        have hh := mul_le_mul_of_nonneg_right h' (mul_nonneg hm (Real.exp_pos (s*(-(101/100:ℝ)*beta))).le)
        nlinarith only [hh]

end
end P1011Caller
end PM1011FinalPart4

section PM1011FinalPart5

open Filter
open scoped Topology

namespace P1011Caller

noncomputable section

def zeta : ℝ := (beta/10000)^2
def bcoef : ℝ := (4/1000:ℝ)*beta
def badPalette (k : ℕ) : ℕ := ⌈bcoef*(k:ℝ)⌉₊

theorem bad_palettes_eventually
    (hWeak : ∀ᶠ j : ℕ in atTop,
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.CliqueFree 3 → ¬ G.Colorable j →
        (44/100:ℝ)*(j:ℝ)^2*Real.log (j:ℝ) ≤ (m:ℝ)) :
    ∀ᶠ k : ℕ in atTop,
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.CliqueFree 3 →
        (m:ℝ) ≤ zeta*((51/100:ℝ)*(k:ℝ)*D k) → G.Colorable (badPalette k) := by
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 hWeak
  have hco : 0 < bcoef := by norm_num [bcoef, beta]
  obtain ⟨K,hK⟩ := exists_nat_ge ((J:ℝ)/bcoef)
  have hlog : ∀ᶠ k : ℕ in atTop,
      max 2 (-2*Real.log bcoef) ≤ Real.log (k:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (1:ℕ), hlog] with k hk hk1 hL
  intro m G htri hm
  by_contra hn
  have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hlk : 0 < Real.log (k:ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hL)
  have hb : bcoef*(k:ℝ) ≤ (badPalette k:ℝ) := Nat.le_ceil _
  have hKb : (J:ℝ) ≤ bcoef*(k:ℝ) := by
    have h := hK.trans (show (K:ℝ) ≤ (k:ℝ) by exact_mod_cast hk)
    have h' := (div_le_iff₀ hco).1 h
    simpa [mul_comm] using h'
  have hJb : J ≤ badPalette k := by exact_mod_cast hKb.trans hb
  have hlogb : (1/2:ℝ)*Real.log (k:ℝ) ≤ Real.log (badPalette k:ℝ) := by
    have hh := Real.log_le_log (mul_pos hco hkR) hb
    rw [Real.log_mul hco.ne' hkR.ne'] at hh
    linarith only [hh,(le_max_right 2 (-2*Real.log bcoef)).trans hL]
  have hWeakb := hJ (badPalette k) hJb m G htri hn
  have hsq : (bcoef*(k:ℝ))^2 ≤ (badPalette k:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb)
      (add_nonneg (Nat.cast_nonneg (badPalette k)) (mul_nonneg hco.le hkR.le))]
  have holder :
       (44/100:ℝ)*(bcoef*(k:ℝ))^2*((1/2:ℝ)*Real.log (k:ℝ)) ≤ (m:ℝ) := by
    calc
      _ ≤ (44/100:ℝ)*(badPalette k:ℝ)^2*((1/2:ℝ)*Real.log (k:ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hlogb
        (by positivity : 0 ≤ (44/100:ℝ)*(badPalette k:ℝ)^2)).trans hWeakb
  simp only [zeta, bcoef, beta, D, sigma] at hm holder
  have hp : 0 < (k:ℝ)^2*Real.log (k:ℝ) := mul_pos (sq_pos_of_pos hkR) hlk
  nlinarith only [hm, holder, hp]

theorem residual_order_eventually
    (hWeak : ∀ᶠ j : ℕ in atTop,
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.CliqueFree 3 → ¬ G.Colorable j →
        (44/100:ℝ)*(j:ℝ)^2*Real.log (j:ℝ) ≤ (m:ℝ)) :
    ∀ᶠ k : ℕ in atTop, ∀ t ≤ T k,
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.CliqueFree 3 →
        ¬ G.Colorable (k-t) → (4/10:ℝ)*(k:ℝ)*D k ≤ (m:ℝ) := by
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.1 hWeak
  have hb1 : 0 < 1-beta := by norm_num [beta]
  obtain ⟨N,hN⟩ := exists_nat_ge ((J:ℝ)/(1-beta))
  have hl : ∀ᶠ k : ℕ in atTop,
      max 2 (-100*Real.log (1-beta)) ≤ Real.log (k:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (1:ℕ),hl] with k hk h1 hlog
  intro t ht m G htri hbad
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hlogpos : 0 ≤ Real.log (k:ℝ) := by
    linarith only [(le_max_left (2:ℝ) (-100*Real.log (1-beta))).trans hlog]
  have hT : (T k:ℝ) ≤ beta*(k:ℝ) := Nat.floor_le (by unfold beta; positivity)
  have htr : (t:ℝ) ≤ beta*(k:ℝ) := (by exact_mod_cast ht : (t:ℝ)≤(T k:ℝ)).trans hT
  have htk : t ≤ k := by
    have hh : beta*(k:ℝ) ≤ k := by unfold beta; nlinarith only [hkp.le]
    exact_mod_cast htr.trans hh
  have hj : (1-beta)*(k:ℝ) ≤ ((k-t:ℕ):ℝ) := by
    rw [Nat.cast_sub htk]
    nlinarith only [htr]
  have hJ1 : (J:ℝ) ≤ (1-beta)*(k:ℝ) := by
    have h' := hN.trans (show (N:ℝ)≤(k:ℝ) by exact_mod_cast hk)
    have hh := (div_le_iff₀ hb1).1 h'
    simpa only [mul_comm] using hh
  have hJ2 : J ≤ k-t := by exact_mod_cast hJ1.trans hj
  have hLj : (99/100:ℝ)*Real.log (k:ℝ) ≤ Real.log ((k-t:ℕ):ℝ) := by
    have hh := Real.log_le_log (mul_pos hb1 hkp) hj
    rw [Real.log_mul hb1.ne' hkp.ne'] at hh
    linarith only [hh, (le_max_right 2 (-100*Real.log (1-beta))).trans hlog]
  have hsq : ((1-beta)*(k:ℝ))^2 ≤ (((k-t:ℕ):ℝ))^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hj)
      (add_nonneg (Nat.cast_nonneg (k-t)) (mul_nonneg hb1.le hkp.le))]
  have hM := hJ (k-t) hJ2 m G htri hbad
  have hQ : (44/100:ℝ)*((1-beta)*(k:ℝ))^2*((99/100:ℝ)*Real.log (k:ℝ)) ≤ (m:ℝ) := by
    calc
      _ ≤ (44/100:ℝ)*(((k-t:ℕ):ℝ))^2*((99/100:ℝ)*Real.log (k:ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (mul_nonneg (by norm_num) hlogpos)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hLj (by positivity :
        0 ≤ (44/100:ℝ)*(((k-t:ℕ):ℝ))^2)).trans hM
  simp only [D, sigma, beta] at hQ ⊢
  have hp : 0 ≤ (k:ℝ)^2*Real.log (k:ℝ) := mul_nonneg (sq_nonneg _) hlogpos
  nlinarith only [hQ,hp]

end
end P1011Caller
end PM1011FinalPart5

section PM1011FinalPart6

open Filter
open scoped Topology

namespace P1011Caller

noncomputable section

theorem exp_small_on_tail {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ∃ S : ℝ, ∀ s ≥ S, Real.exp (-s*c) ≤ q := by
  refine ⟨(1/q)/c, ?_⟩
  intro s hs
  have h1 : 1/q ≤ s*c := (div_le_iff₀ hc).1 hs
  have h2 : 1/q ≤ Real.exp (s*c) := by
    linarith only [h1, Real.add_one_le_exp (s*c)]
  have h3 : 1 ≤ Real.exp (s*c)*q := (div_le_iff₀ hq).1 h2
  rw [neg_mul, Real.exp_neg, ← one_div]
  exact (div_le_iff₀ (Real.exp_pos _)).2 (by simpa [mul_comm] using h3)

theorem choose_potential_coefficients :
    ∃ s C B : ℝ, 0 < s ∧ 2*s ≤ C ∧ 0 < B ∧ B < 1 ∧ s*B ≤ 1/100 ∧
      Real.exp (-s*(eta-(101/100:ℝ)*beta))/eta ≤ zeta ∧
      2*Real.exp (-(1/100:ℝ)*beta*s) ≤ zeta ∧
      ∃ R : ℕ, (1-B/(80*C))^R ≤ (1/2:ℝ) := by
  have h1 : 0 < eta-(101/100:ℝ)*beta := by norm_num [eta,beta]
  have h2 : 0 < (1/100:ℝ)*beta := by norm_num [beta]
  have h3 : 0 < zeta := by norm_num [zeta,beta]
  obtain ⟨A,hA⟩ := exp_small_on_tail h1 (mul_pos h3 (show 0 < eta by norm_num [eta]))
  obtain ⟨Q,hQ⟩ := exp_small_on_tail h2 (by linarith : 0 < zeta/2)
  let s : ℝ := max 1 (max A Q)
  let C : ℝ := 2*s
  let B : ℝ := 1/(100*(s+1))
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs : 0 < s := lt_of_lt_of_le (by norm_num) hs1
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hB1 : B < 1 := by
    dsimp [B]
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hSB : s*B ≤ 1/100 := by
    dsimp [B]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hS1 : A ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hS2 : Q ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨s,C,B,hs,le_rfl,hB,hB1,hSB,?_,?_,?_⟩
  · exact (div_le_iff₀ (by norm_num [eta])).2 (hA s hS1)
  · have hh := hQ s hS2
    have he : -(1/100:ℝ)*beta*s = -s*((1/100:ℝ)*beta) := by ring
    rw [he]
    linarith
  · have hz : 0 < B/(80*C) := div_pos hB (by positivity)
    have hC1 : 1 ≤ 80*C := by dsimp [C]; linarith
    have hz1 : B/(80*C) < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    have ha : 0 ≤ 1-B/(80*C) := by linarith
    have hb : 1-B/(80*C) < 1 := by linarith
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one ha hb
    exact ((tendsto_order.1 ht).2 _ (by norm_num : (0:ℝ)<1/2)).exists.imp
      (fun R h => h.le)

end
end P1011Caller
end PM1011FinalPart6

section PM1011FinalPart7

open Filter
open scoped Topology

namespace P1011Caller

noncomputable section

def f (k : ℕ) : ℝ := (k : ℝ)^2 * Real.log (k:ℝ)
def rq : ℚ := 500000001 / 1000000000
def rc : ℝ := 500000002 / 1000000000

theorem finish_rational_record
    (hRecord : ∀ b : ℕ → ℝ, (∀ x : ℝ, ∃ n, b n < x) →
      ∀ N, ∃ k, N ≤ k ∧ 1 ≤ k ∧ b k < 0 ∧ b k ≤ b (k-1))
    (hDiff : ∀ k : ℕ, 2 ≤ k → f k - f (k-1) ≤
      2*(k:ℝ)*Real.log (k:ℝ)+(k:ℝ))
    (hRegime : ∀ᶠ k : ℕ in atTop,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.CliqueFree 3 → (n:ℝ) ≤ (51/100:ℝ)*(k:ℝ)*D k →
        (∀ v, (G.degree v:ℝ) ≤ D k) → G.Colorable k) :
    (1/2:ℚ) < rq ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
        G.CliqueFree 3 → ¬ G.Colorable k → (rq:ℝ)*f k ≤ (m:ℝ) := by
  classical
  refine ⟨by norm_num [rq], ?_⟩
  by_contra hno
  have hF : ∃ᶠ k : ℕ in atTop,
      ∃ m : ℕ, Bad k m ∧ (m:ℝ) < (rq:ℝ)*f k := by
    have hfreq : ∃ᶠ k : ℕ in atTop, ¬
        (∀ (m : ℕ) (G : SimpleGraph (Fin m)),
          G.CliqueFree 3 → ¬ G.Colorable k → (rq:ℝ)*f k ≤ (m:ℝ)) := by
      intro h
      exact hno (h.mono (fun _ hh => not_not.mp hh))
    apply hfreq.mono
    intro k hk
    push_neg at hk
    obtain ⟨m,G,htri,hbad,hm⟩ := hk
    exact ⟨m,⟨G,htri,hbad⟩,hm⟩
  have hall : ∀ k, ∃ n, Bad k n :=
    all_bad_of_frequent (hF.mono (fun k ⟨n,hn,_⟩ => ⟨n,hn⟩))
  let n := minBadOrder hall
  let b := fun k => (n k:ℝ)-rc*f k
  have hgap : (0:ℝ)<rc-(rq:ℝ) := by norm_num [rc,rq]
  have hb : ∀ x : ℝ, ∃ k, b k<x := by
    intro x
    obtain ⟨N,hN⟩ := exists_nat_gt (-x/(rc-(rq:ℝ)))
    have hlog : ∀ᶠ k : ℕ in atTop, 1 ≤ Real.log (k:ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    obtain ⟨k,⟨m,hm,hsmall⟩,hkN,hk1,hkl⟩ :=
      (hF.and_eventually ((eventually_ge_atTop N).and
        ((eventually_ge_atTop (1:ℕ)).and hlog))).exists
    have hnk : (n k:ℝ) ≤ (m:ℝ) := by
      exact_mod_cast minBadOrder_le hall hm
    have h1 : (1:ℝ)≤k := by exact_mod_cast hk1
    have hfk : (k:ℝ) ≤ f k := by
      unfold f
      have hs : (k:ℝ) ≤ (k:ℝ)^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg (α := ℝ) k)]
      exact hs.trans (by simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hkl (sq_nonneg (k:ℝ))))
    have hBig : -x < (rc-(rq:ℝ))*(k:ℝ) := by
      have h := (div_lt_iff₀ hgap).1 hN
      have hA : -x < (rc-(rq:ℝ))*(N:ℝ) := by simpa only [mul_comm] using h
      exact hA.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hkN) hgap.le)
    have hgrowth := mul_le_mul_of_nonneg_left hfk hgap.le
    exact ⟨k, by dsimp [b]; nlinarith only [hnk,hsmall,hBig,hgrowth]⟩
  have hlog : ∀ᶠ k : ℕ in atTop, (10000000:ℝ) ≤ Real.log (k:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (hRegime.and hlog)
  obtain ⟨k,hk,_,hb0,hdec⟩ := hRecord b hb (max N 2)
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  obtain ⟨hColor,hLog⟩ := hN k ((le_max_left _ _).trans hk)
  obtain ⟨G,htri,hbad⟩ := minBadOrder_spec hall k
  have hkR : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hLg : 0 ≤ Real.log (k:ℝ) := by linarith
  have hord : (n k:ℝ) ≤ (51/100:ℝ)*(k:ℝ)*D k := by
    change (n k:ℝ)-rc*f k < 0 at hb0
    have hx : 0 ≤ f k := mul_nonneg (sq_nonneg _) hLg
    have hCoef : rc ≤ (51/100:ℝ)*(1+sigma) := by norm_num [rc,sigma]
    have h := mul_le_mul_of_nonneg_right hCoef hx
    unfold f at h hb0
    unfold D
    nlinarith only [h,hb0]
  have hDeg (v : Fin (n k)) : (G.degree v:ℝ) ≤ D k := by
    letI : NeZero k := ⟨by omega⟩
    have hNdeg := minBadOrder_neighbor_bound hall G htri hbad v
    have hcast : (n (k-1):ℝ)+(G.degree v:ℝ) ≤ (n k:ℝ) := by
      exact_mod_cast hNdeg
    change (n k:ℝ)-rc*f k ≤ (n (k-1):ℝ)-rc*f (k-1) at hdec
    have hD0 : (G.degree v:ℝ) ≤ rc*(f k-f (k-1)) := by
      nlinarith only [hcast,hdec]
    have hD1 := hD0.trans (mul_le_mul_of_nonneg_left (hDiff k hk2) (by norm_num [rc]))
    apply hD1.trans
    unfold D
    have hcoeff : rc ≤ (1+sigma-2*rc)*Real.log (k:ℝ) := by
      unfold rc sigma
      linarith only [hLog]
    nlinarith only [mul_le_mul_of_nonneg_right hcoeff hkR]
  exact hbad (hColor (n k) G htri hord hDeg)

theorem frozen_parent_of_eventual_order
    (h : (1/2:ℚ) < rq ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
        G.CliqueFree 3 → ¬ G.Colorable k → (rq:ℝ)*f k ≤ (m:ℝ)) :
    ∃ q : ℚ, (1/2:ℚ) < q ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
        ∀ (m : ℕ) (G : SimpleGraph (Fin m)), 2 * k ≤ m → G.CliqueFree 3 →
          ¬ G.Colorable k → (∀ v, k≤(G.neighborSet v).ncard) →
          ((q:ℝ)-ε)*(k:ℝ)^2*Real.log (k:ℝ) ≤ (m:ℝ) := by
  refine ⟨rq,h.1,?_⟩
  intro ε hε
  filter_upwards [h.2, eventually_ge_atTop (1:ℕ)] with k hk hk1
  intro m G _ htri hn _
  have hlog : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
  have hbound := hk m G htri hn
  unfold f at hbound
  calc
    _ ≤ (rq:ℝ)*(k:ℝ)^2*Real.log (k:ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) (sq_nonneg _)) hlog
    _ = (rq:ℝ)*((k:ℝ)^2*Real.log (k:ℝ)) := by ring
    _ ≤ _ := hbound

end
end P1011Caller
end PM1011FinalPart7

section PM1011FinalPart8
open Filter
open scoped Topology BigOperators

namespace P1011Caller

abbrev MolloyHyp : Prop := ∃ d0 : ℕ, ∀ {V : Type} [Fintype V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
  d0 ≤ d → G.CliqueFree 3 → (∀ v, G.degree v ≤ d) →
  G.Colorable ⌈(1+sigma)*(d:ℝ)/Real.log (d:ℝ)⌉₊

theorem fromUniv {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (g : ℕ)
    (h : (G.induce ((Finset.univ : Finset V) : Set V)).Colorable g) :
    G.Colorable g := by
  obtain ⟨c⟩ := h
  refine ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, Finset.mem_univ _⟩) ?_⟩
  intro u v huv
  exact c.valid (v := ⟨u,Finset.mem_univ _⟩) (w := ⟨v,Finset.mem_univ _⟩) huv

theorem molloy09 (hMolloy : MolloyHyp) :
    ∀ᶠ k : ℕ in atTop, ∀ {V : Type} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.CliqueFree 3 →
      (∀ v, (G.degree v:ℝ) ≤ (9/10:ℝ)*(k:ℝ)*Real.log (k:ℝ)) →
      G.Colorable k := by
  obtain ⟨d0, hm⟩ := hMolloy
  have hL : ∀ᶠ k : ℕ in atTop, 2 ≤ Real.log (k:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop d0, eventually_ge_atTop (1:ℕ), hL] with k hk h1 hl
  intro V _ G _ htri hdeg
  let d := ⌊(9/10:ℝ)*(k:ℝ)*Real.log (k:ℝ)⌋₊
  have hkp : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hkdR : (k:ℝ) ≤ (9/10:ℝ)*(k:ℝ)*Real.log (k:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hl hkp.le,hkp.le]
  have hkd : k ≤ d := Nat.le_floor hkdR
  have hd : (d:ℝ) ≤ (9/10:ℝ)*(k:ℝ)*Real.log (k:ℝ) :=
    Nat.floor_le (hkp.le.trans hkdR)
  have hLogd := Real.log_le_log hkp (show (k:ℝ) ≤ (d:ℝ) by exact_mod_cast hkd)
  have hPositive : 0 < Real.log (d:ℝ) := by linarith
  have hc := hm G d (hk.trans hkd) htri (fun u => Nat.le_floor (hdeg u))
  apply hc.mono
  apply Nat.ceil_le.2
  apply (div_le_iff₀ hPositive).2
  calc
    (1+sigma)*(d:ℝ) ≤ (1+sigma)*((9/10:ℝ)*(k:ℝ)*Real.log (k:ℝ)) :=
      mul_le_mul_of_nonneg_left hd (by norm_num [sigma])
    _ ≤ (k:ℝ)*Real.log (k:ℝ) := by
      unfold sigma
      nlinarith only [mul_nonneg hkp.le (show 0 ≤ Real.log (k:ℝ) by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hLogd hkp.le

theorem weak44_of_molloy (hMolloy : MolloyHyp) :
    ∀ᶠ k : ℕ in atTop,
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.CliqueFree 3 → ¬ G.Colorable k →
        (44/100:ℝ)*(k:ℝ)^2*Real.log (k:ℝ) ≤ (m:ℝ) := by
  classical
  obtain ⟨base,hbase⟩ := Filter.eventually_atTop.1 (molloy09 hMolloy)
  have hl : ∀ᶠ k : ℕ in atTop, 1000*Real.log 10 ≤ Real.log (k:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (10*base), eventually_ge_atTop (10:ℕ),hl] with k hb hk hlg
  intro m G htri hn
  let U : Finset (Fin m) := Finset.univ
  have hI v u (hu : u ∈ G.neighborFinset v) w (hw : w ∈ G.neighborFinset v) :
      ¬ G.Adj u w := pm1011_cliqueFree_neighborhood G htri v u w
        (G.mem_neighborFinset v u |>.mp hu) (G.mem_neighborFinset v w |>.mp hw)
  have hmx (j : ℕ) (hj : base ≤ j) (H : Finset (Fin m)) (_ : H ⊆ U)
      (hN : ¬(G.induce (H : Set (Fin m))).Colorable j) :
      ∃ v, (9/10:ℝ)*(j:ℝ)*Real.log (j:ℝ) ≤ ((G.neighborFinset v ∩ H).card:ℝ) := by
    by_contra! hh
    apply hN
    have ht := (SimpleGraph.cliqueFree_induce_iff G (H : Set (Fin m)) 3).2
      (SimpleGraph.CliqueFree.cliqueFreeOn G htri)
    apply hbase j hj (G.induce (H : Set (Fin m))) ht
    intro v
    rw [pm1011_induced_degree_card]
    exact (hh v).le
  have hU : ¬(G.induce (U : Set (Fin m))).Colorable k :=
    fun h => hn (fromUniv G k h)
  have hkp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hlog : (999/1000:ℝ)*Real.log (k:ℝ) ≤ Real.log ((k:ℝ)/10) := by
    rw [Real.log_div hkp.ne' (by norm_num)]
    linarith
  have h := pm1011_point44_from_point9 G U (fun v => G.neighborFinset v) k base hI hmx hU hk
    (by omega) hlog
  simpa [U] using h

abbrev WeightedRegime (C B : ℝ) : Prop :=
    ∀ᶠ k : ℕ in atTop,
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      G.CliqueFree 3 → ¬G.Colorable k →
      (m:ℝ) ≤ (51/100:ℝ)*(k:ℝ)*D k → (∀ v, (G.degree v:ℝ) ≤ D k) →
      ∀ t < T k, ∀ R : Finset (Fin m), (G.induce (R : Set (Fin m))).Colorable t →
      (by
        classical
        exact
          let U : Finset (Fin m) := Finset.univ \ R
          pm1011_weighted_actions G (fun v => G.neighborFinset v) U
            (U.filter fun v => q0 k ≤ ((G.neighborFinset v ∩ U).card:ℝ))
            (D k) B (alpha C k) (xi k))

theorem regime_of_weighted (hMolloy : MolloyHyp)
    (hAction : ∀ C B : ℝ, 0 < C → 0 < B → B<1 →
      (∃ R : ℕ, (1-B/(80*C))^R ≤ (1/2:ℝ)) → WeightedRegime C B) :
    ∀ᶠ k : ℕ in atTop, ∀ (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      G.CliqueFree 3 → (m:ℝ) ≤ (51/100:ℝ)*(k:ℝ)*D k →
      (∀ v, (G.degree v:ℝ) ≤ D k) → G.Colorable k := by
  classical
  obtain ⟨s,C,B,hs,hCs,hB,hB1,hSB,hCold,hHot,hRepeat⟩ := choose_potential_coefficients
  have hC : 0 < C := by linarith
  have hlog : ∀ᶠ k : ℕ in atTop, 1 ≤ Real.log (k:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hAction C B hC hB hB1 hRepeat, good_palettes_eventually hMolloy,
    bad_palettes_eventually (weak44_of_molloy hMolloy),
    final_potential_budget s zeta hs.le hCold hHot, eventually_ge_atTop (10000000:ℕ),
    hlog] with k ha hg hb hf hk hl
  intro m G _ htri hmass hd
  by_contra hn
  let U : Finset (Fin m) := Finset.univ
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hD : 0 < D k := by
    unfold D sigma
    exact mul_pos (mul_pos (by norm_num) hkR) (by linarith)
  have hUC : (U.card:ℝ) = (m:ℝ) := by simp [U]
  have hInit : pm1011_potential (fun v => G.neighborFinset v) U (D k) s ≤ (U.card:ℝ) := by
    unfold pm1011_potential pm1011_potential_weight
    calc
      _ ≤ ∑ _v ∈ U, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        apply mul_nonpos_of_nonneg_of_nonpos hs.le
        apply sub_nonpos.mpr
        apply (div_le_iff₀ hD).mpr
        simpa [U] using hd v
      _ = _ := by simp
  have hEta : 0 < eta := by norm_num [eta]
  have hEta1 : eta < 1 := by norm_num [eta]
  have hAlpha : 0 ≤ alpha C k := div_nonneg hC.le hkR.le
  have hXi : 0 ≤ xi k := div_nonneg (by norm_num) hkR.le
  have hGain := gains k s C hs.le hCs
  have hGood (W : Finset (Fin m)) (_ : W⊆U)
      (hWd : ∀ v∈W, ((G.neighborFinset v ∩ W).card:ℝ) ≤ q1 k) :
      (G.induce (W : Set (Fin m))).Colorable ⌈(1-(1007/1000:ℝ)*beta)*(k:ℝ)⌉₊ := by
    have htriW := (SimpleGraph.cliqueFree_induce_iff G (W : Set (Fin m)) 3).2
      (SimpleGraph.CliqueFree.cliqueFreeOn G htri)
    apply colorable_of_degree_threshold _ _ (fun n => (n:ℝ) ≤ q1 k) htriW
    · intro v
      rw [pm1011_induced_degree_card]
      exact hWd v v.property
    · exact hg
  have hBad (W : Finset (Fin m)) (_ : W⊆U) (hW : (W.card:ℝ) ≤ zeta*(U.card:ℝ)) :
      (G.induce (W : Set (Fin m))).Colorable (badPalette k) := by
    have hZ : 0 ≤ zeta := by unfold zeta; positivity
    rw [hUC] at hW
    exact colorable_on_induced_of_size G W (badPalette k) htri
      (fun n => (n:ℝ) ≤ zeta*((51/100:ℝ)*(k:ℝ)*D k))
      (hW.trans (mul_le_mul_of_nonneg_left hmass hZ)) hb
  have hAll := pm1011_conditional_potential_assembly G (fun v => G.neighborFinset v) U (T k)
    (badPalette k) ⌈(1-(1007/1000:ℝ)*beta)*(k:ℝ)⌉₊ (D k) s B eta
    (alpha C k) (xi k) (rate s k) (q0 k) (q1 k) (zeta*(U.card:ℝ))
    hD hs.le hB.le hEta hEta1 hAlpha hXi hSB hGain.1 hGain.2
    (fun t ht R _ hR => ha m G htri hn hmass hd t ht R hR)
    (hf (U.card:ℝ) _ (Nat.cast_nonneg _) hInit) hBad hGood
  exact hn ((fromUniv G _ hAll).mono (palette_total k hk))

end P1011Caller
end PM1011FinalPart8

section PM1011FinalPart9
open Filter
open scoped Topology BigOperators

namespace P1011Caller

theorem conditional_frozen_of_weighted (hMolloy : MolloyHyp)
    (hAction : ∀ C B : ℝ, 0 < C → 0 < B → B<1 →
      (∃ R : ℕ, (1-B/(80*C))^R ≤ (1/2:ℝ)) → WeightedRegime C B) :
    ∃ q : ℚ, (1/2:ℚ) < q ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
        ∀ (m : ℕ) (G : SimpleGraph (Fin m)), 2 * k ≤ m → G.CliqueFree 3 →
          ¬ G.Colorable k → (∀ v, k≤(G.neighborSet v).ncard) →
          ((q:ℝ)-ε)*(k:ℝ)^2*Real.log (k:ℝ) ≤ (m:ℝ) := by
  apply frozen_parent_of_eventual_order
  exact finish_rational_record pm1011_decreasing_records pm1011_record_f_difference
    (regime_of_weighted hMolloy hAction)

end P1011Caller
end PM1011FinalPart9

section PM1011FinalPart10
open Filter
open scoped Topology BigOperators

namespace P1011Caller

theorem molloy_is_audited : MolloyHyp :=
  MolloyJohansson.colorable sigma (by norm_num [sigma])

theorem frozen_given_weighted
    (hAction : ∀ C B : ℝ, 0 < C → 0 < B → B < 1 →
      (∃ R : ℕ, (1-B/(80*C))^R ≤ (1/2:ℝ)) → WeightedRegime C B) :
    ∃ q : ℚ, (1/2:ℚ) < q ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
        ∀ (m : ℕ) (G : SimpleGraph (Fin m)), 2 * k ≤ m → G.CliqueFree 3 →
          ¬ G.Colorable k → (∀ v, k ≤ (G.neighborSet v).ncard) →
          ((q:ℝ)-ε)*(k:ℝ)^2*Real.log (k:ℝ) ≤ (m:ℝ) :=
  conditional_frozen_of_weighted molloy_is_audited hAction

end P1011Caller
end PM1011FinalPart10

section PM1011FinalPart11
open Filter
open scoped Topology

namespace P1011Caller

theorem complement_palettes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (t j : ℕ)
    (hR : (G.induce (R : Set V)).Colorable t)
    (hU : (G.induce ((Finset.univ \ R : Finset V) : Set V)).Colorable j) :
    G.Colorable (t+j) := by
  classical
  obtain ⟨c⟩ := hR
  obtain ⟨d⟩ := hU
  let P : Finset V := Finset.univ \ R
  have hP {v : V} (hv : v∉R) : v∈P :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩
  let f (v : V) : Fin t ⊕ Fin j := if h : v∈R then Sum.inl (c ⟨v,h⟩)
    else Sum.inr (d ⟨v,hP h⟩)
  refine ⟨SimpleGraph.Coloring.mk (fun v => finSumFinEquiv (f v)) ?_⟩
  intro u v huv he
  have hh := finSumFinEquiv.injective he
  by_cases hu : u∈R <;> by_cases hv : v∈R
  · exact c.valid (v := ⟨u,hu⟩) (w := ⟨v,hv⟩) huv
      (by simpa only [f,dite_eq_left hu,dite_eq_left hv,Sum.inl.injEq] using hh)
  · simp only [f,dite_eq_left hu,dite_eq_right hv,reduceCtorEq] at hh
  · simp only [f,dite_eq_right hu,dite_eq_left hv,reduceCtorEq] at hh
  · exact d.valid (v := ⟨u,hP hu⟩) (w := ⟨v,hP hv⟩) huv
      (by simpa only [f,dite_eq_right hu,dite_eq_right hv,Sum.inr.injEq] using hh)

theorem T_le (k : ℕ) : T k ≤ k := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  apply Nat.floor_le_of_le
  unfold beta
  linarith

theorem residual_volume_of_molloy (hMolloy : MolloyHyp) :
    ∀ᶠ k : ℕ in atTop, ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
      G.CliqueFree 3 → ¬G.Colorable k →
      ∀ t ≤ T k, ∀ R : Finset (Fin m), (G.induce (R : Set (Fin m))).Colorable t →
      (4/10:ℝ)*(k:ℝ)*D k ≤ ((Finset.univ \ R).card:ℝ) := by
  classical
  filter_upwards [residual_order_eventually (weak44_of_molloy hMolloy)] with k hBound
  intro m G htri hn t ht R hR
  let U : Finset (Fin m) := Finset.univ \ R
  let H := G.induce (U : Set (Fin m))
  have htk : t ≤ k := ht.trans (T_le k)
  have hUn : ¬ H.Colorable (k-t) := by
    intro hU
    apply hn
    have horig := complement_palettes G R t (k-t) hR hU
    exact horig.mono (by omega)
  have hTriH : H.CliqueFree 3 :=
    (SimpleGraph.cliqueFree_induce_iff G (U : Set (Fin m)) 3).2
      (SimpleGraph.CliqueFree.cliqueFreeOn G htri)
  obtain ⟨J,hJ,hNJ⟩ := bad_reindex H (k-t) hTriH hUn
  have hh := hBound t ht _ J hJ hNJ
  have hC : Fintype.card (U : Set (Fin m)) = U.card := by simp
  rw [hC] at hh
  exact hh

end P1011Caller
end PM1011FinalPart11

section PM1011FinalPart12
open Filter
open scoped Topology
open Papers.arxiv_2501_00567

namespace P1011Analytic

theorem shearer_scaled_tangent {A D z : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hz : 0 ≤ z) :
    (A * shearerFunc A + (-A^2 * deriv shearerFunc A) * (1-z)) / D
      ≤ (A/D) * shearerFunc (A*z) := by
  have h := mul_le_mul_of_nonneg_left
    (shearerFunc_ge_add_deriv_mul hA (mul_nonneg hA.le hz)) (show 0 ≤ A/D by positivity)
  convert h using 1; ring

theorem tendsto_neg_sq_deriv_div_log :
    Tendsto (fun x : ℝ => -x^2 * deriv shearerFunc x / Real.log x) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlin : Tendsto (fun x : ℝ => 1 + x⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  have hden : Tendsto (fun x : ℝ => 1 - x⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hlog : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlim : Tendsto (fun x : ℝ =>
      ((1 + x⁻¹) * (shearerFunc x / (Real.log x / x)) - (Real.log x)⁻¹) / (1-x⁻¹))
      atTop (𝓝 1) := by
    simpa [Pi.div_def] using ((hlin.mul tendsto_shearerFunc_div_log_div).sub hlog).div hden (by norm_num)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hlo := Real.log_pos hx
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
  have hh := shearerFunc_ode hx0
  have hd : 1 - x⁻¹ ≠ 0 := by
    intro he
    have h1 : x⁻¹ = 1 := by linarith
    have h2 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0.ne'
    rw [h1, mul_one] at h2
    linarith
  field_simp [hx0.ne', hlo.ne', hx1, hd]
  linear_combination hh

noncomputable def scale (c a x : ℝ) : ℝ := c * (x ^ (1-a) * Real.log x)

theorem scale_eq {c a x : ℝ} (hx : 0 < x) :
    scale c a x = x ^ (-a) * c * x * Real.log x := by
  unfold scale
  have hh : x ^ (1-a) = x ^ (-a) * x := by
    rw [show 1-a = -a+1 by ring, Real.rpow_add hx]
    simp
  rw [hh]
  ring

theorem tendsto_scale {c a : ℝ} (hc : 0 < c) (ha : a < 1) :
    Tendsto (scale c a) atTop atTop := by
  have hr : Tendsto (fun x : ℝ => x ^ (1-a)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  exact (hr.atTop_mul_atTop₀ Real.tendsto_log_atTop).const_mul_atTop hc

theorem tendsto_log_scale_div_log {c a : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.log (scale c a x) / Real.log x) atTop (𝓝 (1-a)) := by
  have hl : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    (Asymptotics.isLittleO_iff_tendsto (fun x (hx : id x = 0) => by
      change x = 0 at hx
      simp [hx])).mp Real.isLittleO_log_id_atTop
  have hc0 : Tendsto (fun x : ℝ => Real.log c * (Real.log x)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)
  have ht : Tendsto (fun x : ℝ =>
      Real.log c * (Real.log x)⁻¹ + (1-a) + Real.log (Real.log x) / Real.log x)
      atTop (𝓝 (1-a)) := by
    simpa using (hc0.add tendsto_const_nhds).add (hl.comp Real.tendsto_log_atTop)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := Real.log_pos hx
  have hp : 0 < x ^ (1-a) := Real.rpow_pos_of_pos hx0 _
  rw [scale, Real.log_mul hc.ne' (mul_pos hp hl0).ne', Real.log_mul hp.ne' hl0.ne',
    Real.log_rpow hx0]
  field_simp [hl0.ne']
  ring

theorem eventually_scale_coefficients {c a δ : ℝ} (hc : 0 < c) (ha : a < 1)
    (hδ : δ < 1-a) :
    ∀ᶠ x : ℝ in atTop,
      δ * Real.log x ≤ scale c a x * shearerFunc (scale c a x) ∧
      δ * Real.log x ≤ -(scale c a x)^2 * deriv shearerFunc (scale c a x) := by
  let A := scale c a
  have hA := tendsto_scale hc ha
  have hlog := tendsto_log_scale_div_log (a := a) hc
  have hinf := ((tendsto_shearerFunc_div_log_div.comp hA).mul hlog)
  have hderiv := ((tendsto_neg_sq_deriv_div_log.comp hA).mul hlog)
  have hlim : Tendsto (fun x : ℝ => (A x * shearerFunc (A x)) / Real.log x) atTop (𝓝 (1-a)) := by
    rw [one_mul] at hinf
    apply hinf.congr'
    filter_upwards [hA.eventually (eventually_gt_atTop (1 : ℝ)), eventually_gt_atTop (1 : ℝ)] with x hxA hx
    have hA0 : 0 < A x := by linarith
    have hx0 := Real.log_pos hx
    have hla : 0 < Real.log (A x) := Real.log_pos hxA
    change (shearerFunc (A x) / (Real.log (A x) / A x)) *
      (Real.log (A x) / Real.log x) = _
    field_simp [hA0.ne', hx0.ne', hla.ne']
  have hdlim : Tendsto (fun x : ℝ => (-(A x)^2 * deriv shearerFunc (A x)) / Real.log x)
      atTop (𝓝 (1-a)) := by
    rw [one_mul] at hderiv
    apply hderiv.congr'
    filter_upwards [hA.eventually (eventually_gt_atTop (1 : ℝ)), eventually_gt_atTop (1 : ℝ)] with x hxA hx
    have hx0 := Real.log_pos hx
    have hla : 0 < Real.log (A x) := Real.log_pos hxA
    change ((-(A x)^2 * deriv shearerFunc (A x)) / Real.log (A x)) *
      (Real.log (A x) / Real.log x) = _
    field_simp [hx0.ne', hla.ne']
  filter_upwards [(tendsto_order.mp hlim).1 δ hδ, (tendsto_order.mp hdlim).1 δ hδ,
                  eventually_gt_atTop (1 : ℝ)] with x hx1 hx2 hx
  exact ⟨((lt_div_iff₀ (Real.log_pos hx)).mp hx1).le, ((lt_div_iff₀ (Real.log_pos hx)).mp hx2).le⟩

theorem eventually_scale_tangent {c a δ : ℝ} (hc : 0 < c) (ha : a < 1)
    (hδ : δ < 1-a) :
    ∀ᶠ x : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      δ * Real.log x / D * (2-z) ≤ (scale c a x / D) * shearerFunc (scale c a x * z) := by
  have hA := tendsto_scale hc ha
  filter_upwards [eventually_scale_coefficients hc ha hδ,
    hA.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hxp D hD z hz0 hz1
  let A := scale c a x
  have h1 := mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.mpr hz1)
  calc
    _ = (δ * Real.log x + δ * Real.log x * (1-z)) / D := by ring
    _ ≤ (A * shearerFunc A + (-A^2 * deriv shearerFunc A) * (1-z)) / D :=
      div_le_div_of_nonneg_right (add_le_add hx.1 h1) hD.le
    _ ≤ _ := shearer_scaled_tangent hxp hD hz0

end P1011Analytic
end PM1011FinalPart12

section PM1011FinalPart13
open Filter Papers.arxiv_2501_00567
open scoped Topology

namespace P1011Caller

noncomputable def theta (k : ℕ) : ℝ := (k:ℝ) ^ (-(1/1000:ℝ))
noncomputable def err (k : ℕ) : ℝ := (1/1000:ℝ) / (k:ℝ)
noncomputable def realD (x : ℝ) : ℝ := (1+sigma)*x*Real.log x

theorem eventually_weighted_scale (μ : ℝ) (hμ : 0 < μ) :
    ∀ᶠ k : ℕ in atTop,
      let A := μ * theta k * D k
      (996/1000:ℝ)*D k/(k:ℝ) ≤ A*shearerFunc A ∧
      (996/1000:ℝ)*D k/(k:ℝ) ≤ -A^2*deriv shearerFunc A := by
  have hc : 0 < (1+sigma)*μ := mul_pos (by norm_num [sigma]) hμ
  have h := P1011Analytic.eventually_scale_coefficients
    (a := (1/1000:ℝ)) (δ := (997/1000:ℝ)) hc (by norm_num) (by norm_num)
  have hN := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [hN,eventually_ge_atTop (1:ℕ)] with k hs hk
  have hkR : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hkp : 0 < (k:ℝ) := by linarith
  have hlog := Real.log_nonneg hkR
  have hA :
      P1011Analytic.scale ((1+sigma)*μ) (1/1000:ℝ) (k:ℝ) = μ * theta k * D k := by
    rw [P1011Analytic.scale_eq hkp]
    unfold theta D
    ring
  have hs' : (997/1000:ℝ)*Real.log (k:ℝ) ≤
        P1011Analytic.scale ((1+sigma)*μ) (1/1000:ℝ) (k:ℝ) *
          shearerFunc (P1011Analytic.scale ((1+sigma)*μ) (1/1000:ℝ) (k:ℝ)) ∧
      (997/1000:ℝ)*Real.log (k:ℝ) ≤
        -(P1011Analytic.scale ((1+sigma)*μ) (1/1000:ℝ) (k:ℝ))^2 *
          deriv shearerFunc (P1011Analytic.scale ((1+sigma)*μ) (1/1000:ℝ) (k:ℝ)) := hs
  rw [hA] at hs'
  have hLess : (996/1000:ℝ)*D k/(k:ℝ) ≤ (997/1000:ℝ)*Real.log (k:ℝ) := by
    have hh : (996/1000:ℝ)*D k/(k:ℝ) = ((996/1000:ℝ)*(1+sigma))*Real.log (k:ℝ) := by
      unfold D
      field_simp [hkp.ne']
    rw [hh]
    exact mul_le_mul_of_nonneg_right (by norm_num [sigma]) hlog
  exact ⟨hLess.trans hs'.1,hLess.trans hs'.2⟩

theorem eventually_weighted_tail (B : ℝ) (hB : 0 < B) :
    ∀ᶠ k : ℕ in atTop, 0 < (k:ℝ) ∧ 1 ≤ D k ∧
      0 < theta k ∧ theta k ≤ 1 ∧ theta k ≤ B*Real.log 2/2 ∧
      ((51/100:ℝ)*(k:ℝ)*D k)*Real.exp (-(B*Real.log 2/2)*D k) ≤ err k := by
  let c : ℝ := B*Real.log 2/2
  have hc : 0<c := div_pos (mul_pos hB (Real.log_pos (by norm_num))) (by norm_num)
  have hDR : ∀ᶠ x : ℝ in atTop, x ≤ realD x := by
    filter_upwards [eventually_ge_atTop (0:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 2]
      with x hx hlog
    unfold realD sigma
    nlinarith only [mul_le_mul_of_nonneg_left hlog hx,hx]
  have ht := (P1011Analytic.tendsto_sup_failure_scaled hc hDR).comp tendsto_natCast_atTop_atTop
  have hθ := (tendsto_rpow_neg_atTop (show 0 < (1/1000:ℝ) by norm_num)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually hDR,
    (tendsto_order.mp ht).2 (1/1000:ℝ) (by norm_num),
    (tendsto_order.mp hθ).2 c hc] with k hk hdk hErr hθc
  have hkR : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hkp : 0 < (k:ℝ) := by linarith
  have hDk : (k:ℝ) ≤ D k := hdk
  have hd : 1 ≤ D k := hkR.trans hDk
  have he : (k:ℝ)^2*D k*Real.exp (-c*D k) < (1/1000:ℝ) := hErr
  have hnon : 0 ≤ (k:ℝ)^2*D k*Real.exp (-c*D k) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (Real.exp_pos _).le
  refine ⟨hkp,hd,Real.rpow_pos_of_pos hkp _,Real.rpow_le_one_of_one_le_of_nonpos hkR (by norm_num),hθc.le,?_⟩
  change ((51/100:ℝ)*(k:ℝ)*D k)*Real.exp (-c*D k) ≤ (1/1000:ℝ)/(k:ℝ)
  apply (le_div_iff₀ hkp).2
  calc
    _ = (51/100:ℝ)*((k:ℝ)^2*D k*Real.exp (-c*D k)) := by ring
    _ ≤ 1*((k:ℝ)^2*D k*Real.exp (-c*D k)) := mul_le_mul_of_nonneg_right (by norm_num) hnon
    _ ≤ _ := by simpa only [one_mul] using he.le

end P1011Caller
end PM1011FinalPart13

section PM1011FinalPart14
open Filter Papers.arxiv_2501_00567
open scoped Topology BigOperators

namespace P1011Caller

abbrev WeightedKernel : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (U S : Finset V) (hSU : S⊆U) (N : V→Finset V) (D k B C θ err : ℝ) (R : ℕ)
    (hD : 1≤D) (hk : 0<k) (hB : 0≤B) (hC : 0<C) (hθ : 0<θ) (hθ1 : θ≤1)
    (hRelN : ∀ v∈U,N v=G.neighborFinset v∩U)
    (hNsub : ∀ u,N u⊆U) (hsym : ∀ u v,v∈N u↔u∈N v)
    (hdeg : ∀ u,((N u).card:ℝ)≤D)
    (hSdeg : ∀ u∈S,(999/1000:ℝ)*D≤((N u).card:ℝ))
    (hsizeL : (4/10:ℝ)*k*D≤(U.card:ℝ)) (hsizeU : (U.card:ℝ)≤(51/100:ℝ)*k*D)
    (hpow : (1-B/(80*C))^R≤1/2)
    (hcPlain₁ : (996/1000:ℝ)*D/k≤(θ*D)*shearerFunc (θ*D))
    (hcPlain₂ : (996/1000:ℝ)*D/k≤-(θ*D)^2*deriv shearerFunc (θ*D))
    (hcPri₁ : (996/1000:ℝ)*D/k≤((1/4:ℝ)^R*θ*D)*shearerFunc ((1/4:ℝ)^R*θ*D))
    (hcPri₂ : (996/1000:ℝ)*D/k≤-((1/4:ℝ)^R*θ*D)^2*deriv shearerFunc ((1/4:ℝ)^R*θ*D))
    (hθsmall : θ≤B*Real.log 2/2)
    (hErrBig : (U.card:ℝ)*Real.exp (-(B*Real.log 2/2)*D)≤err)
    (hErr : err≤(1/1000:ℝ)/k),
    pm1011_weighted_actions G N U S D B (C/k) ((104/100:ℝ)/k)

theorem actions_from_kernel (hMolloy : MolloyHyp) (hKernel : WeightedKernel) :
    ∀ C B : ℝ, 0 < C → 0 < B → B < 1 →
      (∃ R : ℕ, (1-B/(80*C))^R ≤ (1/2:ℝ)) → WeightedRegime C B := by
  classical
  intro C B hC hB _ hRepeat
  obtain ⟨r,hr⟩ := hRepeat
  have hμ : 0 < (1/4:ℝ)^r := pow_pos (by norm_num) _
  filter_upwards [eventually_weighted_scale 1 (by norm_num),
    eventually_weighted_scale ((1/4:ℝ)^r) hμ,
    eventually_weighted_tail B hB,
    residual_volume_of_molloy hMolloy] with k hp hq ht hv
  intro m G _ htri hn hm hd t htk R hR
  let U : Finset (Fin m) := Finset.univ \ R
  let N : Fin m → Finset (Fin m) := fun v =>
    if v∈U then G.neighborFinset v∩U else ∅
  let S : Finset (Fin m) :=
    U.filter fun v => q0 k ≤ ((G.neighborFinset v∩U).card:ℝ)
  change pm1011_weighted_actions G (fun v => G.neighborFinset v) U S
    (D k) B (alpha C k) (xi k)
  have hSU : S⊆U := Finset.filter_subset _ _
  have hRel (v : Fin m) (hv : v∈U) : N v=G.neighborFinset v∩U := by
    simp [N,hv]
  have hSub (v : Fin m) : N v⊆U := by
    by_cases hv : v∈U
    · rw [hRel v hv]
      exact Finset.inter_subset_right
    · simp [N,hv]
  have hSym (u v : Fin m) : v∈N u ↔ u∈N v := by
    by_cases hu : u∈U <;> by_cases hv : v∈U
    · simpa [N,hu,hv] using (show G.Adj u v ↔ G.Adj v u from G.adj_comm u v)
    · simp [N,hu,hv]
    · simp [N,hu,hv]
    · simp [N,hu,hv]
  obtain ⟨hk, hD, hθ, hθ1, hθsmall, he⟩ := ht
  have hD0 : 0 ≤ D k := le_trans (by norm_num) hD
  have hdeg (v : Fin m) : ((N v).card:ℝ) ≤ D k := by
    by_cases hv : v∈U
    · rw [hRel v hv]
      have hh : ((G.neighborFinset v∩U).card:ℝ) ≤ ((G.neighborFinset v).card:ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      exact hh.trans (by simpa using hd v)
    · simpa [N,hv] using hD0
  have hsD (v : Fin m) (hs : v∈S) : (999/1000:ℝ)*D k ≤ ((N v).card:ℝ) := by
    rw [hRel v (hSU hs)]
    have hh := (Finset.mem_filter.mp hs).2
    change (1-eta)*D k ≤ _ at hh
    rw [show 1-eta=(999/1000:ℝ) by norm_num [eta]] at hh
    exact hh
  have hVol := hv m G htri hn t htk.le R hR
  have hUcard : (U.card:ℝ) ≤ (m:ℝ) := by
    exact_mod_cast (show U.card ≤ m by simpa using Finset.card_le_univ (s := U))
  have hCap : (U.card:ℝ) ≤ (51/100:ℝ)*(k:ℝ)*D k := hUcard.trans hm
  have hE : (U.card:ℝ)*Real.exp (-(B*Real.log 2/2)*D k) ≤ err k :=
    (mul_le_mul_of_nonneg_right hCap (Real.exp_pos _).le).trans he
  have hAct := hKernel G htri U S hSU N (D k) (k:ℝ) B C (theta k) (err k) r
    hD hk hB.le hC hθ hθ1 hRel hSub hSym hdeg hsD hVol hCap hr
    (by simpa only [one_mul] using hp.1) (by simpa only [one_mul] using hp.2)
    hq.1 hq.2 hθsmall hE le_rfl
  intro lam hl0 hlS hm1
  rcases hAct lam hl0 hlS hm1 with ⟨J,hJ,hI,hW⟩ | ⟨J,hJ,hI,hW⟩
  · exact Or.inl ⟨J,hJ,hI,hW⟩
  · refine Or.inr ⟨J,hJ,hI,?_⟩
    change (104/100:ℝ)/(k:ℝ)*D k ≤ _ at hW ⊢
    convert hW using 1
    apply Finset.sum_congr rfl
    intro v hv
    have hh : G.neighborFinset v∩J=N v∩J := by
      rw [hRel v hv]
      ext w
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨⟨h.1, hJ h.2⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
    rw [hh]

end P1011Caller
end PM1011FinalPart14

section PM1011FinalPart15
open Filter
open scoped Topology

namespace P1011Caller

theorem frozen_given_per_k_kernel (hKernel : WeightedKernel) :
    ∃ q : ℚ, (1/2:ℚ) < q ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
        ∀ (m : ℕ) (G : SimpleGraph (Fin m)), 2 * k ≤ m → G.CliqueFree 3 →
          ¬ G.Colorable k → (∀ v, k ≤ (G.neighborSet v).ncard) →
          ((q:ℝ)-ε)*(k:ℝ)^2*Real.log (k:ℝ) ≤ (m:ℝ) :=
  frozen_given_weighted (actions_from_kernel molloy_is_audited hKernel)

end P1011Caller
end PM1011FinalPart15

section PM1011FinalPart16
open Filter
open scoped Topology

namespace P1011Caller

theorem final_l_erdos_p1011 :
    ∃ q : ℚ, (1/2:ℚ) < q ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
        ∀ (m : ℕ) (G : SimpleGraph (Fin m)), 2 * k ≤ m → G.CliqueFree 3 →
          ¬ G.Colorable k → (∀ v, k ≤ (G.neighborSet v).ncard) →
          ((q:ℝ)-ε)*(k:ℝ)^2*Real.log (k:ℝ) ≤ (m:ℝ) :=
  frozen_given_per_k_kernel pm1011_actual_weighted_actions

end P1011Caller
end PM1011FinalPart16

theorem goal : (
  ∃ r : ℚ, (1 / 2 : ℚ) < r ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
        ∀ (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
          2 * k ≤ m → G.CliqueFree 3 → ¬ G.Colorable k →
          (∀ v : Fin m, k ≤ (G.neighborSet v).ncard) →
          (∃ v, (fun v : Fin m => (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤
          ((Finset.univ.filter (fun u => G.Adj v u)).card : ℝ)) v) →
          (∀ v, (fun v : Fin m => (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤
          ((Finset.univ.filter (fun u => G.Adj v u)).card : ℝ)) v → ¬ (fun v : Fin m =>
          let U := Finset.univ.filter (fun u => G.Adj v u)
          let W := Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
          let t := fun w => (U.filter (fun u => G.Adj u w)).card
          ((∑ w ∈ W, t w * (t w - 1) : ℕ) : ℝ) ≤
            (3 / 4 : ℝ) * ((k : ℝ) * (U.card : ℝ))) v) →
          ((r : ℝ) - ε) * (k : ℝ)^2 * Real.log (k : ℝ) ≤ (m : ℝ)
) :=
  by
    obtain ⟨q,hq,h⟩ := P1011Caller.final_l_erdos_p1011
    refine ⟨q,hq,?_⟩
    intro ε hε
    filter_upwards [h ε hε] with k hk
    intro m G
    intros
    exact hk m G (by assumption) (by assumption) (by assumption) (by assumption)
end ProofMeshHelpers
example : proofMeshFrozenType := @goal
end ProofMesh.Node_p1011_pm_high_rich_walk_slack_20261209_v1
end
