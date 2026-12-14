import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleDyadic
import Conjectures.Goldbach.PrimeProductRectangleEnergy.ProjectiveLayerAudit
import Conjectures.Goldbach.PrimeProductRectangleEnergy.SharpStFieldBridge

namespace RectangleWeightedST
open Finset RectangleSharp

variable {F : Type} [Field F] [DecidableEq F]

def incidences (P S : Finset (F×F)) :=
  (P ×ˢ S).filter (fun z => z.1.2 = z.2.1*z.1.1+z.2.2)

theorem incidence_bound (q : ℕ) [CharP F q] (hq : q≠0)
    (P S : Finset (F×F)) (h : P.card*S.card≤q^3) :
    ((incidences P S).card:ℝ)≤
      3*((P.card:ℝ)*(S.card:ℝ))^((2:ℝ)/3)+(P.card:ℝ)+(S.card:ℝ) := by
  classical
  have hEq : (incidences P S).card =
      RectangleSTCount.I P S := by
    rw [RectanglePrimeField.count_pairs]
    unfold incidences
    apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter] <;> rfl
  rw [hEq]
  exact RectanglePrimeField.graphST_subcritical q hq P S h

theorem layer_root {I : Type} (S : Finset I) (w : I→ℕ) (j M D : ℕ)
    (h1 : ∑ x∈S,w x≤M^3) (h2 : ∑ x∈S,w x^2≤D) :
    (2^j:ℝ)*root3 ((RectangleDyadic.layer S w j).card:ℝ)^2 ≤ (M:ℝ)*root3 (D:ℝ) := by
  let k := (2:ℕ)^j
  have hk : 0 < k := by dsimp [k]; positivity
  let L := S.filter (fun x => k≤w x)
  have hc : (RectangleDyadic.layer S w j).card≤L.card :=
    Finset.card_le_card (fun x hx => Finset.mem_filter.mpr
      ⟨(RectangleDyadic.layer_bounds hx).1,(RectangleDyadic.layer_bounds hx).2.1⟩)
  have h0 := ProjectiveLayer.layer_interp S w hk h1 h2
  have hS : root3 ((RectangleDyadic.layer S w j).card:ℝ) ≤ root3 (L.card:ℝ) := by
    apply root3_mono (by positivity)
    exact_mod_cast hc
  have hMr : root3 ((M:ℝ)^3) = M := by
    have he : (root3 ((M:ℝ)^3))^3 = (M:ℝ)^3 := root3_cube (by positivity)
    exact (pow_left_inj₀ (root3_nonneg (by positivity)) (by positivity) (by decide : (3:ℕ)≠0)).mp he
  have hg := (le_div_iff₀ (show 0 < (k:ℝ) by exact_mod_cast hk)).mp h0
  have hg' : (k:ℝ)*root3 (L.card:ℝ)^2 ≤ (M:ℝ)*root3 (D:ℝ) := by
    push_cast at hg
    rw [hMr] at hg
    simpa [L,mul_comm,k] using hg

  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (root3_nonneg (by positivity)) hS 2)
    (by positivity : 0 ≤ (2:ℝ)^j)).trans (by exact_mod_cast hg')

theorem weighted (q : ℕ) [CharP F q] (hq : q≠0)
    (P S : Finset (F×F)) (wP wS : F×F→ℕ) (M Dp Ds : ℕ)
    (hcap : P.card*S.card≤q^3)
    (hP : ∀ x∈P,wP x≤M) (hS : ∀ y∈S,wS y≤M)
    (hP1 : ∑ x∈P,wP x≤M^3) (hP2 : ∑ x∈P,(wP x)^2≤Dp)
    (hS1 : ∑ y∈S,wS y≤M^3) (hS2 : ∑ y∈S,(wS y)^2≤Ds) :
    (∑ z∈incidences P S,(wP z.1:ℝ)*(wS z.2:ℝ)) ≤
      4*((Nat.log 2 M+1:ℕ):ℝ)^2*(3*(M:ℝ)^2*root3 (Dp:ℝ)*root3 (Ds:ℝ)+2*(M:ℝ)^4) := by
  classical
  let H := incidences P S
  let g (z : (F×F)×(F×F)) := wP z.1*wS z.2
  let W (T : Finset ((F×F)×(F×F))) := ∑ z∈T,g z
  let n := Nat.log 2 M+1
  have hH (z : (F×F)×(F×F)) (hz : z∈H) : z.1∈P ∧ z.2∈S :=
    Finset.mem_product.mp (Finset.mem_filter.mp hz).1
  change (∑ z∈H,(wP z.1:ℝ)*(wS z.2:ℝ)) ≤ _
  have hW (T : Finset ((F×F)×(F×F))) :
      (W T:ℝ) = ∑ z∈T,(wP z.1:ℝ)*(wS z.2:ℝ) := by simp [W,g]
  rw [←hW]
  by_cases hzero : W H=0
  · rw [hzero,Nat.cast_zero]
    have hd := root3_nonneg (show 0 ≤ (Dp:ℝ) by positivity)
    have he := root3_nonneg (show 0 ≤ (Ds:ℝ) by positivity)
    positivity
  obtain ⟨i,_,_,hi⟩ := RectangleDyadic.capture H (fun z=>wP z.1) g M
    (fun z hz => hP _ (hH z hz).1) (by intro z _ hz; simp [g,hz]) (Nat.pos_of_ne_zero hzero)
  let H₁ := RectangleDyadic.layer H (fun z=>wP z.1) i
  have hhi : W H≤n*W H₁ := hi
  have hW1 : 0 < W H₁ := by
    by_contra! h
    have hz : W H₁=0 := Nat.eq_zero_of_le_zero h
    rw [hz,mul_zero] at hhi
    exact hzero (Nat.eq_zero_of_le_zero hhi)
  obtain ⟨j,_,hJ,hj⟩ := RectangleDyadic.capture H₁ (fun z=>wS z.2) g M
    (fun z hz => hS _ (hH z (RectangleDyadic.layer_bounds hz).1).2)
    (by intro z _ hz; simp [g,hz]) hW1
  let H₂ := RectangleDyadic.layer H₁ (fun z=>wS z.2) j
  let E := RectangleDyadic.layer P wP i
  let G := RectangleDyadic.layer S wS j
  let k := (2:ℕ)^i
  let l := (2:ℕ)^j
  have hsplit (z : (F×F)×(F×F)) (hz : z∈H₂) : z.1∈E ∧ z.2∈G := by
    obtain ⟨hz1,hpos2,hl⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz0,hpos1,hk⟩ := Finset.mem_filter.mp hz1
    obtain ⟨hzP,hzS⟩ := hH z hz0
    exact ⟨Finset.mem_filter.mpr ⟨hzP,hpos1,hk⟩,Finset.mem_filter.mpr ⟨hzS,hpos2,hl⟩⟩
  have hsub₂ : H₂⊆incidences E G := by
    intro z hz
    obtain ⟨ha,hb⟩ := hsplit z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,
      (Finset.mem_filter.mp (RectangleDyadic.layer_bounds (RectangleDyadic.layer_bounds hz).1).1).2⟩
  have h2 : W H₂ ≤ 4*k*l*(incidences E G).card := by
    calc
      _ ≤ ∑ z∈H₂,(2*k)*(2*l) := Finset.sum_le_sum (fun z hz =>
        let hz' := hsplit z hz
        Nat.mul_le_mul (RectangleDyadic.layer_bounds hz'.1).2.2.le
          (RectangleDyadic.layer_bounds hz'.2).2.2.le)
      _ = H₂.card*((2*k)*(2*l)) := by simp
      _ ≤ (incidences E G).card*((2*k)*(2*l)) := Nat.mul_le_mul_right _ (Finset.card_le_card hsub₂)
      _ = _ := by ring
  have hmain : W H≤4*n^2*k*l*(incidences E G).card := by
    calc
      _ ≤ n*W H₁ := hhi
      _ ≤ n*(n*W H₂) := Nat.mul_le_mul_left _ hj
      _ ≤ n*(n*(4*k*l*(incidences E G).card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ = _ := by ring
  have hmain' : (W H:ℝ)≤4*(n:ℝ)^2*(k:ℝ)*(l:ℝ)*((incidences E G).card:ℝ) := by exact_mod_cast hmain
  have heP : E⊆P := fun _ hz => (RectangleDyadic.layer_bounds hz).1
  have hgS : G⊆S := fun _ hz => (RectangleDyadic.layer_bounds hz).1
  have hcap' := (Nat.mul_le_mul (Finset.card_le_card heP) (Finset.card_le_card hgS)).trans hcap
  have hst := incidence_bound q hq E G hcap'
  have hkM : (k:ℝ)≤M := by
    obtain ⟨z,hz⟩ := hJ
    exact_mod_cast ((RectangleDyadic.layer_bounds (hsplit z hz).1).2.1.trans (hP _ (heP (hsplit z hz).1)))
  have hlM : (l:ℝ)≤M := by
    obtain ⟨z,hz⟩ := hJ
    exact_mod_cast ((RectangleDyadic.layer_bounds (hsplit z hz).2).2.1.trans (hS _ (hgS (hsplit z hz).2)))
  have he1 : (k:ℝ)*(E.card:ℝ)≤(M:ℝ)^3 := by
    have hn : E.card*k≤M^3 := by
      calc
        _ = ∑ _z∈E,k := by simp
        _ ≤ ∑ z∈E,wP z := Finset.sum_le_sum (fun _ hz => (RectangleDyadic.layer_bounds hz).2.1)
        _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg heP (by simp)).trans hP1
    exact_mod_cast (by simpa [Nat.mul_comm] using hn : k*E.card≤M^3)
  have hg1 : (l:ℝ)*(G.card:ℝ)≤(M:ℝ)^3 := by
    have hn : G.card*l≤M^3 := by
      calc
        _ = ∑ _z∈G,l := by simp
        _ ≤ ∑ z∈G,wS z := Finset.sum_le_sum (fun _ hz => (RectangleDyadic.layer_bounds hz).2.1)
        _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hgS (by simp)).trans hS1
    exact_mod_cast (by simpa [Nat.mul_comm] using hn : l*G.card≤M^3)
  have he2 : (k:ℝ)*root3 (E.card:ℝ)^2≤(M:ℝ)*root3 (Dp:ℝ) := by
    simpa [E,k] using layer_root P wP i M Dp hP1 hP2
  have hg2 : (l:ℝ)*root3 (G.card:ℝ)^2≤(M:ℝ)*root3 (Ds:ℝ) := by
    simpa [G,l] using layer_root S wS j M Ds hS1 hS2
  have hrE : 0≤root3 (E.card:ℝ) := root3_nonneg (by positivity)
  have hrG : 0≤root3 (G.card:ℝ) := root3_nonneg (by positivity)
  have hrP : 0≤root3 (Dp:ℝ) := root3_nonneg (by positivity)
  have hrS : 0≤root3 (Ds:ℝ) := root3_nonneg (by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity),←root3_sq (by positivity),←root3_sq (by positivity)] at hst
  have hup : (k:ℝ)*(l:ℝ)*((incidences E G).card:ℝ) ≤
      3*(M:ℝ)^2*root3 (Dp:ℝ)*root3 (Ds:ℝ)+2*(M:ℝ)^4 := by
    calc
      _ ≤ (k:ℝ)*(l:ℝ)*(3*(root3 (E.card:ℝ)^2*root3 (G.card:ℝ)^2)+(E.card:ℝ)+(G.card:ℝ)) :=
        mul_le_mul_of_nonneg_left hst (by positivity)
      _ = 3*((k:ℝ)*root3 (E.card:ℝ)^2)*((l:ℝ)*root3 (G.card:ℝ)^2)+
          ((k:ℝ)*(E.card:ℝ))*(l:ℝ)+((l:ℝ)*(G.card:ℝ))*(k:ℝ) := by ring
      _ ≤ 3*((M:ℝ)*root3 (Dp:ℝ))*((M:ℝ)*root3 (Ds:ℝ))+
          ((M:ℝ)^3)*(M:ℝ)+((M:ℝ)^3)*(M:ℝ) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ 4*(n:ℝ)^2*((k:ℝ)*(l:ℝ)*((incidences E G).card:ℝ)) := hmain'.trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left hup (by positivity)

end RectangleWeightedST
