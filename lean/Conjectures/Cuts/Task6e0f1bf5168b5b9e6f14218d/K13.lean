import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K01
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K06
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K11
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd95x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MThr
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd55x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x21
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
section
noncomputable section
namespace CutSound.Out95G
open Finset
theorem dig_split {X M B lo d K : ℕ} (hX : X = lo + M * (d + B * K)) (hlo : lo < M) (hd : d < B) :
    Nat.mod (X / M) B = d := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le lo) hlo
  rw [hX, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hlo, zero_add, Layout.lmod_add_mul, Layout.lmod_of_lt hd]
theorem gw_lt (b : ℕ) (f : ℕ → ℕ) (hb : 0 < b) : ∀ n, (∀ i < n, f i < b) → Signed.gword b n f < b ^ n
  | 0, _ => by simp [Signed.gword]
  | n + 1, hf => by
    have ih := gw_lt b f hb n (fun i hi => hf i (by omega))
    have h1 : f n + 1 ≤ b := hf n (by omega)
    have e := Nat.mul_le_mul h1 (le_refl (b ^ n))
    rw [Layout.gword_succ, pow_succ]
    nlinarith
theorem gw_split3 (B s t : ℕ) (f : ℕ → ℕ) :
    Signed.gword B (s + (1 + t)) f =
      Signed.gword B s f + B ^ s * (f s + B * Signed.gword B t (fun j => f (s + (1 + j)))) := by
  rw [Layout.gword_split B s (1 + t) f, Layout.gword_split B 1 t]
  simp only [Signed.gword, Finset.sum_range_one, pow_zero, mul_one, add_zero, pow_one]
theorem enc_digit (w h n : ℕ) (D : ℕ → ℕ → ℕ) (hD : ∀ l < n, ∀ s < h, D l s < 2 ^ w) {l s : ℕ}
    (hl : l < n) (hs : s < h) :
    Nat.mod (Layout.enc (2 ^ w) h n D / 2 ^ (2 * h * w * l + (h + s) * w)) (2 ^ w) = D l s := by
  have hM : (2:ℕ) ^ (2 * h * w * l + (h + s) * w) = (((2:ℕ) ^ w) ^ (2 * h)) ^ l * (2 ^ w) ^ h * (2 ^ w) ^ s := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    ring
  have hd := hD l hl s hs
  have hB : 0 < 2 ^ w := Nat.two_pow_pos w
  rw [hM]
  obtain ⟨r, rfl⟩ : ∃ r, n = l + (1 + r) := ⟨n - (l + 1), by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, h = s + (1 + t) := ⟨h - (s + 1), by omega⟩
  have hP : 0 < ((2:ℕ) ^ w) ^ (s + (1 + t)) := pow_pos hB _
  have hQ : 0 < ((2:ℕ) ^ w) ^ (2 * (s + (1 + t))) := pow_pos hB _
  have hV : ∀ i < l, ((2:ℕ) ^ w) ^ (s + (1 + t)) * Signed.gword (2 ^ w) (s + (1 + t)) (D i) <
      ((2:ℕ) ^ w) ^ (2 * (s + (1 + t))) := by
    intro i hi
    have g := gw_lt (2 ^ w) (D i) hB (s + (1 + t)) (fun j hj => hD i (by omega) j hj)
    have e : ((2:ℕ) ^ w) ^ (2 * (s + (1 + t))) = ((2:ℕ) ^ w) ^ (s + (1 + t)) * ((2:ℕ) ^ w) ^ (s + (1 + t)) := by
      ring
    rw [e]
    nlinarith
  have hG1 := gw_lt (((2:ℕ) ^ w) ^ (2 * (s + (1 + t))))
    (fun i => ((2:ℕ) ^ w) ^ (s + (1 + t)) * Signed.gword (2 ^ w) (s + (1 + t)) (D i)) hQ l hV
  have hGs : Signed.gword (2 ^ w) s (D l) + 1 ≤ ((2:ℕ) ^ w) ^ s :=
    gw_lt (2 ^ w) (D l) hB s (fun j hj => hD l (by omega) j (by omega))
  refine dig_split (lo := Signed.gword (((2:ℕ) ^ w) ^ (2 * (s + (1 + t)))) l
      (fun i => ((2:ℕ) ^ w) ^ (s + (1 + t)) * Signed.gword (2 ^ w) (s + (1 + t)) (D i)) +
      ((((2:ℕ) ^ w) ^ (2 * (s + (1 + t)))) ^ l * (((2:ℕ) ^ w) ^ (s + (1 + t)) * Signed.gword (2 ^ w) s (D l))))
    (K := Signed.gword (2 ^ w) t (fun j => D l (s + (1 + j))) + ((2:ℕ) ^ w) ^ t *
      Signed.gword (((2:ℕ) ^ w) ^ (2 * (s + (1 + t)))) r
        (fun j => ((2:ℕ) ^ w) ^ (s + (1 + t)) * Signed.gword (2 ^ w) (s + (1 + t)) (D (l + (1 + j))))) ?_ ?_ hd
  · unfold Layout.enc
    rw [gw_split3 _ l r, gw_split3 (2 ^ w) s t (D l)]
    ring
  · have a1 := Nat.mul_le_mul (le_refl ((((2:ℕ) ^ w) ^ (2 * (s + (1 + t)))) ^ l * ((2:ℕ) ^ w) ^ (s + (1 + t)))) hGs
    have a2 := Nat.mul_le_mul (le_refl ((((2:ℕ) ^ w) ^ (2 * (s + (1 + t)))) ^ l))
      (show 1 ≤ ((2:ℕ) ^ w) ^ (s + (1 + t)) from hP)
    nlinarith
theorem enc_lt (w h n : ℕ) (D : ℕ → ℕ → ℕ) (hD : ∀ l < n, ∀ s < h, D l s < 2 ^ w) :
    Layout.enc (2 ^ w) h n D < 2 ^ (2 * h * w * n) := by
  have hB : 0 < 2 ^ w := Nat.two_pow_pos w
  have e : (2:ℕ) ^ (2 * h * w * n) = (((2:ℕ) ^ w) ^ (2 * h)) ^ n := by
    simp only [← pow_mul]
    congr 1
    ring
  rw [e]
  unfold Layout.enc
  refine gw_lt _ _ (pow_pos hB _) n (fun i hi => ?_)
  show ((2:ℕ) ^ w) ^ h * Signed.gword (2 ^ w) h (D i) < ((2:ℕ) ^ w) ^ (2 * h)
  have g := gw_lt (2 ^ w) (D i) hB h (fun j hj => hD i hi j hj)
  have hP : 0 < ((2:ℕ) ^ w) ^ h := pow_pos hB _
  have e2 : ((2:ℕ) ^ w) ^ (2 * h) = ((2:ℕ) ^ w) ^ h * ((2:ℕ) ^ w) ^ h := by ring
  rw [e2]
  nlinarith
theorem slotD_enc {p : Pilot.NodesPK.ParamsP} {j h w n : ℕ} (hlb : p.lb.getD j 0 = 2 * h * w) (hhs : p.hs = h)
    (hw : p.w.getD j 0 = w) (D : ℕ → ℕ → ℕ) (hD : ∀ l < n, ∀ s < h, D l s < 2 ^ w) :
    (∀ l < n, ∀ b < p.hs, BridgeP.slotD p j (Layout.enc (2 ^ w) h n D) l b = D l b) ∧
      Layout.enc (2 ^ w) h n D < 2 ^ (p.lb.getD j 0 * n) := by
  refine ⟨fun l hl b hb => ?_, ?_⟩
  · have hb' : b < h := hhs ▸ hb
    unfold BridgeP.slotD
    rw [hlb, hhs, hw]
    exact enc_digit w h n D hD hl hb'
  · rw [hlb]
    exact enc_lt w h n D hD
theorem bz_val {w : ℕ} (hw : 2 ≤ w) (E : ℕ → ℕ → ℤ) (l s : ℕ) (hx : |E l s| < 2 ^ (w - 2)) :
    ((ChainR.bz w E l s : ℕ) : ℤ) = E l s + 2 ^ (w - 1) ∧ ChainR.bz w E l s < 2 ^ w := by
  unfold ChainR.bz
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 2 := ⟨w - 2, by omega⟩
  rw [show v + 2 - 2 = v by omega] at hx
  rw [show v + 2 - 1 = v + 1 by omega]
  have e1 : (2:ℤ) ^ (v + 1) = 2 * 2 ^ v := by ring
  have e2 : (2:ℕ) ^ (v + 2) = 4 * 2 ^ v := by ring
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have hp : (0:ℤ) ≤ E l s + 2 ^ (v + 1) := by
    rw [e1]
    linarith
  have hc := Int.toNat_of_nonneg hp
  refine ⟨hc, ?_⟩
  have h3 : (((E l s + 2 ^ (v + 1)).toNat : ℕ) : ℤ) < ((4 * 2 ^ v : ℕ) : ℤ) := by
    rw [hc]
    push_cast
    rw [e1]
    linarith
  rw [e2]
  exact_mod_cast h3
theorem dig_lev {p : Pilot.NodesPK.ParamsP} {j h w n : ℕ} (hlb : p.lb.getD j 0 = 2 * h * w) (hhs : p.hs = h)
    (hw : p.w.getD j 0 = w) (hw2 : 2 ≤ w) (E : ℕ → ℕ → ℤ) (hE : ∀ l < n, ∀ s < h, |E l s| < 2 ^ (w - 2)) :
    (∀ l < n, ∀ b < p.hs,
      (BridgeP.slotD p j (Layout.enc (2 ^ w) h n (ChainR.bz w E)) l b : ℤ) = E l b + 2 ^ (w - 1)) ∧
      Layout.enc (2 ^ w) h n (ChainR.bz w E) < 2 ^ (p.lb.getD j 0 * n) := by
  have hD : ∀ l < n, ∀ s < h, ChainR.bz w E l s < 2 ^ w := fun l hl s hs => (bz_val hw2 E l s (hE l hl s hs)).2
  obtain ⟨h1, h2⟩ := slotD_enc hlb hhs hw (ChainR.bz w E) hD
  refine ⟨fun l hl b hb => ?_, h2⟩
  have hb' : b < h := hhs ▸ hb
  rw [h1 l hl b hb]
  exact (bz_val hw2 E l b (hE l hl b hb')).1
structure GBd (h b : ℕ) (J : ChainG.GIn) (m : ChainG.Len) : Prop where
  b2 : ∀ l < m.m2, ∀ s < h, ChainG.g2 h J l s < 2 ^ b
  b3 : ∀ l < m.m3, ∀ s < h, ChainG.g3 h J m l s < 2 ^ b
  b4 : ∀ l < m.m4, ∀ s < h, ChainG.g4 h J m l s < 2 ^ b
  b5 : ∀ l < m.m5, ∀ s < h, ChainG.g5 h J m l s < 2 ^ b
  b6 : ∀ l < m.m6, ∀ s < h, ChainG.g6 h J m l s < 2 ^ b
  b7 : ∀ l < m.m7, ∀ s < h, ChainG.g7 h J m l s < 2 ^ b
def gk (h : ℕ) (J : ChainG.GIn) (m : ChainG.Len) (k : ℕ) : ℕ → ℕ → ℕ :=
  match k with
  | 2 => ChainG.g2 h J
  | 3 => ChainG.g3 h J m
  | 4 => ChainG.g4 h J m
  | 5 => ChainG.g5 h J m
  | 6 => ChainG.g6 h J m
  | _ => ChainG.g7 h J m
theorem gb_k {h b : ℕ} {J : ChainG.GIn} {m : ChainG.Len} (B : GBd h b J m) :
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < LaneQ.mlk 0 m k, ∀ s < h, gk h J m k l s < 2 ^ b := by
  intro k h2 h7
  interval_cases k
  · exact B.b2
  · exact B.b3
  · exact B.b4
  · exact B.b5
  · exact B.b6
  · exact B.b7
theorem rmul_kr (h La Lb : ℕ) (ar ai br bi : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainLinkCG.rmul h La Lb 1 0 (-1) ar ai br bi l s =
      ChainLinkT.rmulT h La Lb (ChainCXS.krc false 1 0).a1 (ChainCXS.krc false 1 0).a2 (ChainCXS.krc false 1 0).a3
        (ChainCXS.krc false 1 0).b1 (ChainCXS.krc false 1 0).b2 (ChainCXS.krc false 1 0).b3 ar ai br bi l s := by
  simp only [ChainCXS.krc, Bool.cond_false, neg_zero]
  exact (ChainCXS.rmulT_untw h La Lb 1 0 (-1) ar ai br bi l s).symm
theorem rmul_ki (h La Lb : ℕ) (ar ai br bi : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainLinkCG.rmul h La Lb 0 1 0 ar ai br bi l s =
      ChainLinkT.rmulT h La Lb (ChainCXS.kic false 1 0).a1 (ChainCXS.kic false 1 0).a2 (ChainCXS.kic false 1 0).a3
        (ChainCXS.kic false 1 0).b1 (ChainCXS.kic false 1 0).b2 (ChainCXS.kic false 1 0).b3 ar ai br bi l s := by
  simp only [ChainCXS.kic, Bool.cond_false, neg_zero]
  exact (ChainCXS.rmulT_untw h La Lb 0 1 0 ar ai br bi l s).symm
theorem achain_dom {h n0 nw nr na nm : ℕ} {m : ChainG.Len} {T : SokC.CT} {X : ChainLinkCG.PLev}
    {J : ChainG.GIn} (C : ChainLinkCG.AChain h (-1) 0 n0 nw nr na nm m T X)
    (e0 : J.n0 = n0) (ew : J.nw = nw) (er : J.nr = nr) (ea : J.na = na) (em : J.nm = nm)
    (dp : ChainCXS.NDom false T.P0re T.P0im (SokG.castA J.p0))
    (dw : ChainCXS.NDom false T.Wre T.Wim (SokG.castA J.wv))
    (dr : ChainCXS.NDom false T.R1re T.R1im (SokG.castA J.r1))
    (da : ChainCXS.NDom false T.Are T.Aim (SokG.castA J.av))
    (dm : ChainCXS.NDom false T.Amre T.Amim (SokG.castA J.am)) :
    ChainCXS.NDom false X.r2 X.i2 (SokG.castA (ChainG.g2 h J)) ∧
    ChainCXS.NDom false X.r3 X.i3 (SokG.castA (ChainG.g3 h J m)) ∧
    ChainCXS.NDom false X.r4 X.i4 (SokG.castA (ChainG.g4 h J m)) ∧
    ChainCXS.NDom false X.r5 X.i5 (SokG.castA (ChainG.g5 h J m)) ∧
    ChainCXS.NDom false X.r6 X.i6 (SokG.castA (ChainG.g6 h J m)) ∧
    ChainCXS.NDom false X.r7 X.i7 (SokG.castA (ChainG.g7 h J m)) := by
  have L2 : ChainCXS.NDom false X.r2 X.i2 (SokG.castA (ChainG.g2 h J)) := by
    rw [SokC.g2_cast, e0, ew, er]
    intro l s
    rw [C.r2 l s, C.i2 l s, rmul_kr, rmul_kr, rmul_ki, rmul_ki]
    exact ChainCXS.pnb_add (ChainCXS.pnb_rmulT ChainCXS.tw00 dp dw l s)
      (ChainCXS.pnb_rmulT ChainCXS.tw00 dr (ChainCXS.pnb_lsh dr) l s)
  have L3 : ChainCXS.NDom false X.r3 X.i3 (SokG.castA (ChainG.g3 h J m)) := by
    have q := ChainCXS.lev_step ChainCXS.tw00 L2 dm (fun l s => (C.r3 l s).trans (rmul_kr _ _ _ _ _ _ _ l s))
      (fun l s => (C.i3 l s).trans (rmul_ki _ _ _ _ _ _ _ l s))
    rw [← em] at q
    exact q
  have L4 : ChainCXS.NDom false X.r4 X.i4 (SokG.castA (ChainG.g4 h J m)) :=
    ChainCXS.lev_step ChainCXS.tw00 L2 L2 (fun l s => (C.r4 l s).trans (rmul_kr _ _ _ _ _ _ _ l s))
      (fun l s => (C.i4 l s).trans (rmul_ki _ _ _ _ _ _ _ l s))
  have dA : ChainCXS.NDom false (Layout.lsh T.Are) (Layout.lsh T.Aim) (SokG.castA (Layout.lsh J.av)) := by
    rw [SokG.castA_lsh]
    exact ChainCXS.pnb_lsh da
  have L5 : ChainCXS.NDom false X.r5 X.i5 (SokG.castA (ChainG.g5 h J m)) := by
    have q := ChainCXS.lev_step ChainCXS.tw00 L4 dA (fun l s => (C.r5 l s).trans (rmul_kr _ _ _ _ _ _ _ l s))
      (fun l s => (C.i5 l s).trans (rmul_ki _ _ _ _ _ _ _ l s))
    rw [← ea] at q
    exact q
  have L6 : ChainCXS.NDom false X.r6 X.i6 (SokG.castA (ChainG.g6 h J m)) :=
    ChainCXS.lev_step ChainCXS.tw00 L4 L2 (fun l s => (C.r6 l s).trans (rmul_kr _ _ _ _ _ _ _ l s))
      (fun l s => (C.i6 l s).trans (rmul_ki _ _ _ _ _ _ _ l s))
  have L7 : ChainCXS.NDom false X.r7 X.i7 (SokG.castA (ChainG.g7 h J m)) :=
    ChainCXS.lev_step ChainCXS.tw00 L5 L2 (fun l s => (C.r7 l s).trans (rmul_kr _ _ _ _ _ _ _ l s))
      (fun l s => (C.i7 l s).trans (rmul_ki _ _ _ _ _ _ _ l s))
  exact ⟨L2, L3, L4, L5, L6, L7⟩
theorem pair_bnd {h n0 nw nr na nm : ℕ} {m : ChainG.Len} {T : SokC.CT} {X : ChainLinkCG.PLev}
    {J : ChainG.GIn} (C : ChainLinkCG.AChain h (-1) 0 n0 nw nr na nm m T X)
    (e0 : J.n0 = n0) (ew : J.nw = nw) (er : J.nr = nr) (ea : J.na = na) (em : J.nm = nm)
    (dp : ChainCXS.NDom false T.P0re T.P0im (SokG.castA J.p0))
    (dw : ChainCXS.NDom false T.Wre T.Wim (SokG.castA J.wv))
    (dr : ChainCXS.NDom false T.R1re T.R1im (SokG.castA J.r1))
    (da : ChainCXS.NDom false T.Are T.Aim (SokG.castA J.av))
    (dm : ChainCXS.NDom false T.Amre T.Amim (SokG.castA J.am)) :
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ l s, |LaneQ.levPr ⟨T, X⟩ k l s| ≤ (gk h J m k l s : ℤ) ∧
      |LaneQ.levPi ⟨T, X⟩ k l s| ≤ (gk h J m k l s : ℤ) := by
  obtain ⟨L2, L3, L4, L5, L6, L7⟩ := achain_dom C e0 ew er ea em dp dw dr da dm
  intro k h2 h7 l s
  interval_cases k
  · exact ChainCXS.pnb_r (L2 l s)
  · exact ChainCXS.pnb_r (L3 l s)
  · exact ChainCXS.pnb_r (L4 l s)
  · exact ChainCXS.pnb_r (L5 l s)
  · exact ChainCXS.pnb_r (L6 l s)
  · exact ChainCXS.pnb_r (L7 l s)
theorem real_dom {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (m : ChainG.Len) (D : SokG.DomIn I J) :
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ l s, |LaneQ.levR h I m k l s| ≤ (gk h J m k l s : ℤ) := by
  intro k h2 h7 l s
  interval_cases k
  · have q := (ChainCXS.r2c_dom (h := h) (Or.inl rfl) false D).1 l s
    rw [ChainCXS.r2c_one] at q
    exact q
  · have q := (ChainCXS.r3c_dom (h := h) (Or.inl rfl) false m D).1 l s
    rw [ChainCXS.r3c_one] at q
    exact q
  · have q := (ChainCXS.r4c_dom (h := h) (Or.inl rfl) false m D).1 l s
    rw [ChainCXS.r4c_one] at q
    exact q
  · have q := (ChainCXS.r5c_dom (h := h) (Or.inl rfl) false m D).1 l s
    rw [ChainCXS.r5c_one] at q
    exact q
  · have q := (ChainCXS.r6c_dom (h := h) (Or.inl rfl) false m D).1 l s
    rw [ChainCXS.r6c_one] at q
    exact q
  · have q := (ChainCXS.r7c_dom (h := h) (Or.inl rfl) false m D).1 l s
    rw [ChainCXS.r7c_one] at q
    exact q
section Plan
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
theorem compX_r (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ)
    (m : ChainG.Len) {j : ℕ} (hk : kd.getD j 0 = 0) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (LanePlan.pPlan h kd n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (ch (j + 1)) a0 P0 W R1 A Am)) m j =
      LaneQ.levR h (OrdQD.irQ S (ch j) a0 n P0 W R1 A Am) m := by
  unfold LaneQ.compX
  rw [if_pos hk]
theorem compX_re (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ)
    (m : ChainG.Len) {j j' : ℕ} (hj' : j + 1 = j') (hk : kd.getD j 0 = 1) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (LanePlan.pPlan h kd n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (ch (j + 1)) a0 P0 W R1 A Am)) m j =
      LaneQ.levPr ⟨OrdQD.ctQ S (ch j) (ch j') a0 P0 W R1 A Am,
        LanePlan.aLev h (-1) 0 n (n + 1) n n (n + 1) m (OrdQD.ctQ S (ch j) (ch j') a0 P0 W R1 A Am)⟩ := by
  subst hj'
  unfold LaneQ.compX
  rw [if_neg (show ¬ (kd.getD j 0 = 0) by omega), if_neg (show ¬ (kd.getD j 0 = 2) by omega)]
  unfold LanePlan.pPlan
  rw [LanePlan.qOf_of_one hk]
theorem compX_im (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ)
    (m : ChainG.Len) {i j : ℕ} (hij : j = i + 1) (hk : kd.getD j 0 = 2) (hki : kd.getD i 0 = 1) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (LanePlan.pPlan h kd n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (ch (j + 1)) a0 P0 W R1 A Am)) m j =
      LaneQ.levPi ⟨OrdQD.ctQ S (ch i) (ch j) a0 P0 W R1 A Am,
        LanePlan.aLev h (-1) 0 n (n + 1) n n (n + 1) m (OrdQD.ctQ S (ch i) (ch j) a0 P0 W R1 A Am)⟩ := by
  subst hij
  unfold LaneQ.compX
  rw [if_neg (show ¬ (kd.getD (i + 1) 0 = 0) by omega), if_pos hk]
  show LaneQ.levPi (LanePlan.pPlan h kd n (n + 1) n n (n + 1) m
    (fun j => OrdQD.ctQ S (ch j) (ch (j + 1)) a0 P0 W R1 A Am) (i + 1 - 1)) = _
  rw [Nat.add_sub_cancel]
  unfold LanePlan.pPlan
  rw [LanePlan.qOf_of_one hki]
theorem stw_of {w m n : ℕ} {s : Bool} {V : ℕ} {X : ℕ → ℕ → ℤ} (H : PWord95.WRep h w n s V X) (hV : 1 ≤ V) :
    ChainCXS.STw h w m s V (Layout.enc ((2:ℤ) ^ w) h n X) := by
  have e := H hV
  unfold ChainCXS.STw ChainR.TR Int.ModEq
  rw [← e]
theorem cxrep_of (S : LinkG.Slot G h) {w a0 n : ℕ} {cr ci : G → ℤ} {P0 W R1 A Am : G → ℕ → ℕ}
    {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hr : PWord95.CoordRep S w cr a0 n P0 W R1 A Am g.P0r g.Wr g.Rr g.Ar g.Mr re.P0 re.W re.R1 re.A re.Am)
    (hi : PWord95.CoordRep S w ci a0 n P0 W R1 A Am g.P0i g.Wi g.Ri g.Ai g.Mi im.P0 im.W im.R1 im.A im.Am)
    (k23 : ChainCXS.okOf23 false 0 h w g re im = true) (kA : ChainCXS.okOfA false 0 h w g re im = true)
    (m : ChainG.Len) :
    ChainCXS.CXRep h w m n (n + 1) n n (n + 1) g re im (OrdQD.ctQ S cr ci a0 P0 W R1 A Am) := by
  obtain ⟨k1, _⟩ := ChainCXS.band_split k23
  obtain ⟨k2, _⟩ := ChainCXS.band_split k1
  obtain ⟨hL, _⟩ := ChainCXS.band_split k2
  obtain ⟨kA1, _⟩ := ChainCXS.band_split kA
  obtain ⟨pAr, pAi⟩ := ChainCXS.band_split kA1
  have pos : ∀ v ∈ [re.P0, im.P0, re.W, im.W, re.R1, im.R1, re.Am, im.Am,
      Pilot.CheckP.xform false g.P0r g.P0i g.P0x re.P0 im.P0, Pilot.CheckP.xform false g.Rr g.Ri g.Rx re.R1 im.R1],
      1 ≤ v := fun v hv => Nat.le_of_ble_eq_true (List.all_eq_true.mp hL v hv)
  exact ⟨⟨stw_of hr.p0 (pos _ (by simp)), stw_of hi.p0 (pos _ (by simp))⟩,
    ⟨stw_of hr.wv (pos _ (by simp)), stw_of hi.wv (pos _ (by simp))⟩,
    ⟨stw_of hr.r1 (pos _ (by simp)), stw_of hi.r1 (pos _ (by simp))⟩,
    ⟨stw_of hr.av (Nat.le_of_ble_eq_true pAr), stw_of hi.av (Nat.le_of_ble_eq_true pAi)⟩,
    ⟨stw_of hr.am (pos _ (by simp)), stw_of hi.am (pos _ (by simp))⟩⟩
set_option maxHeartbeats 1000000 in
theorem cx_words (S : LinkG.Slot G h) {w b a0 n : ℕ} (hbw : b + 2 ≤ w) (hw : 0 < w) (hh : 0 < h)
    (hlb : 2 ≤ 2 * h * w) (m2 m3 m4 m5 m6 m7 : ℕ) (o3 : m3 ≤ m2) (o4 : m4 ≤ m2) (o5 : m5 ≤ m4)
    (o6 : m6 ≤ m4) (o7 : m7 ≤ m6) (o75 : m7 ≤ m5) {cr ci : G → ℤ}
    (hb : ∀ x, ChainCXS.pnb false (cr x) (ci x) 1) {P0 W R1 A Am : G → ℕ → ℕ} {g : Pilot.CheckP.CXSg}
    {re im : Pilot.Check95.WR}
    (hr : PWord95.CoordRep S w cr a0 n P0 W R1 A Am g.P0r g.Wr g.Rr g.Ar g.Mr re.P0 re.W re.R1 re.A re.Am)
    (hi : PWord95.CoordRep S w ci a0 n P0 W R1 A Am g.P0i g.Wi g.Ri g.Ai g.Mi im.P0 im.W im.R1 im.A im.Am)
    (k23 : ChainCXS.okOf23 false 0 h w g re im = true) (kA : ChainCXS.okOfA false 0 h w g re im = true)
    (GB : GBd h b (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7
        (fun cs => Pilot.CheckP.bodyCX false 0 h w cs g re im (fun _ F => Pilot.CheckP.bias2 cs F)) =
      ChainCXS.cxWords h w ⟨m2, m3, m4, m5, m6, m7⟩
        (LanePlan.aLev h (-1) 0 n (n + 1) n n (n + 1) ⟨m2, m3, m4, m5, m6, m7⟩ (OrdQD.ctQ S cr ci a0 P0 W R1 A Am)) := by
  obtain ⟨dp, dw, dr, da, dm⟩ := DomQ.ndom_ctQ S hb a0 n P0 W R1 A Am
  have D : ChainCXS.DomX false 0 1 0 (Pilot.CheckP.xsgOf false 0 g)
      (ChainCXS.xinOf false 1 0 0 n (n + 1) n n (n + 1) g (OrdQD.ctQ S cr ci a0 P0 W R1 A Am))
      (OrdQD.ctQ S cr ci a0 P0 W R1 A Am) (DomQ.gQ S a0 n P0 W R1 A Am) :=
    ⟨ChainCXS.xsgt_of false 1 0 0 n (n + 1) n n (n + 1) g _, ChainCXS.tw00, rfl, rfl, rfl, rfl, rfl, rfl,
      dp, dw, dr, da, dm⟩
  obtain ⟨e, C⟩ := ChainCXS.gauss_cx hw hh hlb ⟨m2, m3, m4, m5, m6, m7⟩ o3 o4 o5 o6 o7 o75 g re im
    n (n + 1) n n (n + 1) (OrdQD.ctQ S cr ci a0 P0 W R1 A Am)
    (ChainCXS.xw_of false 0 1 0 ChainCXS.tw00 (cxrep_of S hr hi k23 kA _) k23 kA)
    (ChainCXS.sokcx_of_dom hbw _ D GB.b2 GB.b3 GB.b4 GB.b5 GB.b6 GB.b7)
  exact e.trans (congrArg (ChainCXS.cxWords h w ⟨m2, m3, m4, m5, m6, m7⟩)
    (ChainCXS.achain_unique C (LanePlan.aLev_achain h (-1) 0 n (n + 1) n n (n + 1) _ _)))
set_option maxHeartbeats 1000000 in
theorem r_words (S : LinkG.Slot G h) {w b a0 n : ℕ} (hbw : b + 2 ≤ w) (hw : 0 < w) (hh : 0 < h)
    (hlb : 2 ≤ 2 * h * w) (m2 m3 m4 m5 m6 m7 : ℕ) (o3 : m3 ≤ m2) (o4 : m4 ≤ m2) (o5 : m5 ≤ m4)
    (o6 : m6 ≤ m4) (o7 : m7 ≤ m6) (o75 : m7 ≤ m5) {c : G → ℤ} (hc : ∀ x, |c x| ≤ 1)
    {P0 W R1 A Am : G → ℕ → ℕ} {s0 sw sr sa sm : Bool} (hsx : Pilot.ChainH.sx s0 sw = true)
    {x : Pilot.Check95.WR}
    (H : PWord95.CoordRep S w c a0 n P0 W R1 A Am s0 sw sr sa sm x.P0 x.W x.R1 x.A x.Am)
    (hx : x.toList.all (fun v => Nat.ble 1 v) = true)
    (GB : GBd h b (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7
        (fun cs => Pilot.CheckP.bodyR 0 h w cs false x (fun _ F => Pilot.CheckP.fixR cs sm sa F)) =
      ChainCXS.rcWords h w ⟨m2, m3, m4, m5, m6, m7⟩ 1 (OrdQD.irQ S c a0 n P0 W R1 A Am) := by
  have pos : ∀ v ∈ x.toList, 1 ≤ v := fun v hv => Nat.le_of_ble_eq_true (List.all_eq_true.mp hx v hv)
  have p0 : 1 ≤ x.P0 := pos _ (by simp [Pilot.Check95.WR.toList])
  have pW : 1 ≤ x.W := pos _ (by simp [Pilot.Check95.WR.toList])
  have pR : 1 ≤ x.R1 := pos _ (by simp [Pilot.Check95.WR.toList])
  have pA : 1 ≤ x.A := pos _ (by simp [Pilot.Check95.WR.toList])
  have pM : 1 ≤ x.Am := pos _ (by simp [Pilot.Check95.WR.toList])
  have hneg : false = !(Pilot.ChainH.sx s0 sw) := by
    simp only [hsx, Bool.not_true]
  refine ChainCXS.bodyR_fix 0 h w hw hh hlb ⟨m2, m3, m4, m5, m6, m7⟩ o3 o4 o5 o6 o7 o75 1 (ChainCXS.fc0 h w)
    false s0 sw sr sa sm hneg (OrdQD.irQ S c a0 n P0 W R1 A Am) x ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show ChainR.TR h w m2 x.P0
      (Layout.enc ((2:ℤ) ^ w) h n (GaussG.zsv s0 (fun l b => LinkG.prjc S c P0 (a0 + l) b)))
    rw [ChainCXS.enc_sv]
    exact stw_of H.p0 p0
  · show ChainR.TR h w m2 (x.W * Pilot.CheckP.foldC 0 h w)
      (Layout.enc ((2:ℤ) ^ w) h (n + 1) (GaussG.zsv sw (fun l b => LinkG.prjc S c W (a0 + l) b)) *
        (((2:ℤ) ^ w) ^ h + 1))
    rw [ChainCXS.enc_sv, ← ChainCXS.fc0 h w, ← ChainCXS.sgv_mulr]
    exact ChainCXS.stw_mulc _ (stw_of H.wv pW)
  · show ChainR.TR h w m2 x.R1
      (Layout.enc ((2:ℤ) ^ w) h n (GaussG.zsv sr (fun l b => LinkG.prjc S c R1 (a0 + l) b)))
    rw [ChainCXS.enc_sv]
    exact stw_of H.r1 pR
  · show ChainR.TR h w m2 (x.R1 * (Pilot.CheckP.foldC 0 h w <<< (2 * h * w)))
      (Layout.enc ((2:ℤ) ^ w) h (1 + n) (Layout.lsh (GaussG.zsv sr (fun l b => LinkG.prjc S c R1 (a0 + l) b))) *
        (((2:ℤ) ^ w) ^ h + 1))
    rw [SokC.lsh_sv, ChainCXS.enc_sv, ← ChainCXS.fc0 h w, ← ChainCXS.sgv_mulr, Nat.shiftLeft_eq,
      show x.R1 * (Pilot.CheckP.foldC 0 h w * 2 ^ (2 * h * w)) =
        x.R1 * 2 ^ (2 * h * w) * Pilot.CheckP.foldC 0 h w by ring]
    exact ChainCXS.stw_mulc _ (ChainCXS.stw_lsh (stw_of H.r1 pR))
  · show ChainR.TR h w m4 (x.A * (Pilot.CheckP.foldC 0 h w <<< (2 * h * w)))
      (Layout.enc ((2:ℤ) ^ w) h (1 + n) (Layout.lsh (GaussG.zsv sa (fun l b => LinkG.prjc S c A (a0 + l) b))) *
        (((2:ℤ) ^ w) ^ h + 1))
    rw [SokC.lsh_sv, ChainCXS.enc_sv, ← ChainCXS.fc0 h w, ← ChainCXS.sgv_mulr, Nat.shiftLeft_eq,
      show x.A * (Pilot.CheckP.foldC 0 h w * 2 ^ (2 * h * w)) =
        x.A * 2 ^ (2 * h * w) * Pilot.CheckP.foldC 0 h w by ring]
    exact ChainCXS.stw_mulc _ (ChainCXS.stw_lsh (stw_of H.av pA))
  · show ChainR.TR h w m2 (x.Am * Pilot.CheckP.foldC 0 h w)
      (Layout.enc ((2:ℤ) ^ w) h (n + 1) (GaussG.zsv sm (fun l b => LinkG.prjc S c Am (a0 + l) b)) *
        (((2:ℤ) ^ w) ^ h + 1))
    rw [ChainCXS.enc_sv, ← ChainCXS.fc0 h w, ← ChainCXS.sgv_mulr]
    exact ChainCXS.stw_mulc _ (stw_of H.am pM)
  · exact ChainCXS.sokc_of_dom hbw (Or.inl rfl) _ _
      (ChainCXS.domIn_sg s0 sw sr sa sm (DomQ.domIn_irQ S hc a0 n P0 W R1 A Am))
      GB.b2 GB.b3 GB.b4 GB.b5 GB.b6 GB.b7
end Plan
theorem cxR_get (h w n : ℕ) (m : ChainG.Len) (A : ℕ) (T : SokC.CT) (X : ChainLinkCG.PLev) :
    ∀ k, 2 ≤ k → k ≤ 7 → (A :: ChainCXS.cxWordsR h w m X).getD (k - 1) 0 =
      Layout.enc (2 ^ w) h (LaneQ.mlk n m k) (ChainR.bz w (LaneQ.levPr ⟨T, X⟩ k)) := by
  intro k h2 h7
  interval_cases k <;> rfl
theorem cxI_get (h w n : ℕ) (m : ChainG.Len) (A : ℕ) (T : SokC.CT) (X : ChainLinkCG.PLev) :
    ∀ k, 2 ≤ k → k ≤ 7 → (A :: ChainCXS.cxWordsI h w m X).getD (k - 1) 0 =
      Layout.enc (2 ^ w) h (LaneQ.mlk n m k) (ChainR.bz w (LaneQ.levPi ⟨T, X⟩ k)) := by
  intro k h2 h7
  interval_cases k <;> rfl
theorem r_get (h w n : ℕ) (m : ChainG.Len) (A : ℕ) (I : ChainR.SIn) :
    ∀ k, 2 ≤ k → k ≤ 7 → (A :: ChainCXS.rcWords h w m 1 I).getD (k - 1) 0 =
      Layout.enc (2 ^ w) h (LaneQ.mlk n m k) (ChainR.bz w (LaneQ.levR h I m k)) := by
  intro k h2 h7
  interval_cases k
  · show Layout.enc (2 ^ w) h m.m2 (ChainR.bz w (ChainPXS.r2c 1 h false I)) =
      Layout.enc (2 ^ w) h m.m2 (ChainR.bz w (ChainR.r2 h false I))
    rw [ChainCXS.r2c_one]
  · show Layout.enc (2 ^ w) h m.m3 (ChainR.bz w (ChainPXS.r3c 1 h false I m)) =
      Layout.enc (2 ^ w) h m.m3 (ChainR.bz w (ChainR.r3 h false I m))
    rw [ChainCXS.r3c_one]
  · show Layout.enc (2 ^ w) h m.m4 (ChainR.bz w (ChainPXS.r4c 1 h false I m)) =
      Layout.enc (2 ^ w) h m.m4 (ChainR.bz w (ChainR.r4 h false I m))
    rw [ChainCXS.r4c_one]
  · show Layout.enc (2 ^ w) h m.m5 (ChainR.bz w (ChainPXS.r5c 1 h false I m)) =
      Layout.enc (2 ^ w) h m.m5 (ChainR.bz w (ChainR.r5 h false I m))
    rw [ChainCXS.r5c_one]
  · show Layout.enc (2 ^ w) h m.m6 (ChainR.bz w (ChainPXS.r6c 1 h false I m)) =
      Layout.enc (2 ^ w) h m.m6 (ChainR.bz w (ChainR.r6 h false I m))
    rw [ChainCXS.r6c_one]
  · show Layout.enc (2 ^ w) h m.m7 (ChainR.bz w (ChainPXS.r7c 1 h false I m)) =
      Layout.enc (2 ^ w) h m.m7 (ChainR.bz w (ChainR.r7 h false I m))
    rw [ChainCXS.r7c_one]
end CutSound.Out95G
end
end
section
noncomputable section
namespace CutSound.BoxG
open Finset
def cuW (h w m2 m3 m4 m5 m6 m7 : ℕ) : Pilot.ChainH.CU :=
  ⟨Word.packed (2 * h * w) m2 (fun _ => 1), ChainG.mhW h w m2, ChainG.mhW h w m3, ChainG.mhW h w m4,
    ChainG.mhW h w m5, ChainG.mhW h w m6, ChainG.mhW h w m7⟩
theorem cstU_eq {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CU → α) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 k =
      ChainG.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => k ⟨cu.one, cu.mh2, cu.mh3, cu.mh4, cu.mh5, cu.mh6, cu.mh7⟩) :=
  rfl
theorem cstU_pk {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (hlb : 2 ≤ 2 * h * w) (k : Pilot.ChainH.CU → α)
    (h3 : m3 ≤ m2) (h4 : m4 ≤ m2) (h5 : m5 ≤ m2) (h6 : m6 ≤ m2) (h7 : m7 ≤ m2) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 k = k (cuW h w m2 m3 m4 m5 m6 m7) := by
  rw [cstU_eq]
  exact ChainG.cstU_spec h w m2 m3 m4 m5 m6 m7 hlb
    (fun cu => k ⟨cu.one, cu.mh2, cu.mh3, cu.mh4, cu.mh5, cu.mh6, cu.mh7⟩) h3 h4 h5 h6 h7
theorem chainG_pc {α : Type} (h : ℕ) (cu : Pilot.ChainH.CU) (w P0 W R1 A Am : ℕ) (k : List ℕ → α) :
    Pilot.ChainH.chainG h cu w P0 (W * Pilot.ChainH.cm h w) R1 (R1 * (Pilot.ChainH.cm h w <<< (2 * h * w)))
        (A * (Pilot.ChainH.cm h w <<< (2 * h * w))) (Am * Pilot.ChainH.cm h w) k =
      ChainG.chainG h ⟨cu.one, cu.mh2, cu.mh3, cu.mh4, cu.mh5, cu.mh6, cu.mh7⟩ w P0 (W * LayoutNat.cm h w) R1
        (R1 * LayoutNat.cT h w) (A * LayoutNat.cT h w) (Am * LayoutNat.cm h w) k :=
  rfl
set_option maxHeartbeats 8000000 in
theorem tB_eq (TW B t2 t3 t4 t5 t6 t7 P0 W R1 A Am : ℕ) :
    Pilot.ChainH.chainT TW B t2 t3 t4 t5 t6 t7 P0 W R1 A Am (fun _ D => D.all (fun d => d == 0)) =
      S1I.tBool TW B ⟨t2, t3, t4, t5, t6, t7⟩ P0 W R1 A Am := by
  simp only [S1I.tBool, Pilot.ChainH.chainT, ChainT.chainT, ChainUW.natStrict_eq, Word.strict_eq,
    Pilot.ChainH.tchk, ChainT.tchk]
  try rfl
set_option maxHeartbeats 8000000 in
theorem bodyGT_ok (h w b TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok) =
      ((Pilot.ChainH.chainT TW B t2 t3 t4 t5 t6 t7 T.P0 T.W T.R1 T.A T.Am (fun _ D => D.all (fun d => d == 0)) &&
        (Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F)).all
          (fun f => (f &&& Pilot.ChainH.chkWord cu h w b) == 0)) && G.toList.all (fun v => Nat.ble 1 v)) := by
  simp only [Pilot.CheckP.bodyGT, Pilot.ChainH.chainG, Pilot.ChainH.chainT, ChainUW.natStrict_eq]
  try rfl
set_option maxHeartbeats 8000000 in
theorem bodyGT_out (h w b TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F) =
      Pilot.ChainH.chainG h cu w G.P0 (G.W * Pilot.ChainH.cm h w) G.R1 (G.R1 * (Pilot.ChainH.cm h w <<< (2 * h * w)))
        (G.A * (Pilot.ChainH.cm h w <<< (2 * h * w))) (G.Am * Pilot.ChainH.cm h w) (fun F => F) := by
  simp only [Pilot.CheckP.bodyGT, Pilot.ChainH.chainG, Pilot.ChainH.chainT, ChainUW.natStrict_eq]
  try rfl
theorem tins_wr {h TW : ℕ} {J : ChainG.GIn} {re : Pilot.Check95.WR} {V0 Vw Vr Va Vm : ℕ}
    (hre : re = ⟨V0, Vw, Vr, Va, Vm⟩) (H : S1I.TIns h TW J V0 Vw Vr Va Vm) :
    S1I.TIns h TW J re.P0 re.W re.R1 re.A re.Am := by
  subst hre
  exact H
theorem levR_gk (h : ℕ) (J : ChainG.GIn) (m : ChainG.Len) :
    ∀ k, 2 ≤ k → k ≤ 7 → LaneQ.levR h (ChainLinkG.toS J) m k = SokG.castA (Out95G.gk h J m k) := by
  obtain ⟨-, e2, e3, e4, e5, e6, e7⟩ := LaneQ.levR_toS h J m
  intro k h2 h7
  interval_cases k
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
theorem gfit {h w : ℕ} {J : ChainG.GIn} {m : ChainG.Len} (ok : ChainG.GOK h w J m) (n : ℕ) :
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < LaneQ.mlk n m k, ∀ s < h, Out95G.gk h J m k l s < 2 ^ w := by
  intro k h2 h7
  interval_cases k
  · exact ChainG.g2_fit h w m.m2 J ok.U2
  · exact (LayoutNat.fold_fits w h m.m3 _ ok.U3).2
  · exact (LayoutNat.fold_fits w h m.m4 _ ok.U4).2
  · exact (LayoutNat.fold_fits w h m.m5 _ ok.U5).2
  · exact (LayoutNat.fold_fits w h m.m6 _ ok.U6).2
  · exact (LayoutNat.fold_fits w h m.m7 _ ok.U7).2
theorem g_get (h w n m2 m3 m4 m5 m6 m7 A : ℕ) (J : ChainG.GIn) :
    ∀ k, 2 ≤ k → k ≤ 7 → (A :: [Layout.enc (2 ^ w) h m2 (ChainG.g2 h J),
      Layout.enc (2 ^ w) h m3 (ChainG.g3 h J ⟨m2, m3, m4, m5, m6, m7⟩),
      Layout.enc (2 ^ w) h m4 (ChainG.g4 h J ⟨m2, m3, m4, m5, m6, m7⟩),
      Layout.enc (2 ^ w) h m5 (ChainG.g5 h J ⟨m2, m3, m4, m5, m6, m7⟩),
      Layout.enc (2 ^ w) h m6 (ChainG.g6 h J ⟨m2, m3, m4, m5, m6, m7⟩),
      Layout.enc (2 ^ w) h m7 (ChainG.g7 h J ⟨m2, m3, m4, m5, m6, m7⟩)]).getD (k - 1) 0 =
      Layout.enc (2 ^ w) h (LaneQ.mlk n ⟨m2, m3, m4, m5, m6, m7⟩ k) (Out95G.gk h J ⟨m2, m3, m4, m5, m6, m7⟩ k) := by
  intro k h2 h7
  interval_cases k <;> rfl
section Gen
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
theorem grep_wr {S : LinkG.Slot G h} {w a0 n : ℕ} {P0 W R1 A Am : G → ℕ → ℕ} {re : Pilot.Check95.WR}
    {V0 Vw Vr Va Vm : ℕ} (hre : re = ⟨V0, Vw, Vr, Va, Vm⟩)
    (H : PWord95.GRep S w a0 n P0 W R1 A Am V0 Vw Vr Va Vm) :
    PWord95.GRep S w a0 n P0 W R1 A Am re.P0 re.W re.R1 re.A re.Am := by
  subst hre
  exact H
theorem irQ_toS (S : LinkG.Slot G h) {c : G → ℤ} (hc : ∀ x, c x = 1) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) :
    OrdQD.irQ S c a0 n P0 W R1 A Am = ChainLinkG.toS (DomQ.gQ S a0 n P0 W R1 A Am) := by
  have e : ∀ F : G → ℕ → ℕ, (fun l b => LinkG.prjc S c F (a0 + l) b) =
      SokG.castA (fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), F x (a0 + l)) := fun F => by
    funext l b
    exact PWord95.prjc_one S hc F (a0 + l) b
  rw [PWord95.irQ_eq, e P0, e W, e R1, e A, e Am]
  all_goals rfl
set_option maxHeartbeats 4000000 in
theorem gbox (S : LinkG.Slot G h) {w b TW a0 n m2 m3 m4 m5 m6 m7 t2 t3 t4 t5 t6 t7 : ℕ}
    {P0 W R1 A Am : G → ℕ → ℕ} {Gw Tw : Pilot.Check95.WR}
    (hw : 0 < w) (hh : 0 < h) (hbw : b ≤ w) (hlb : 2 ≤ 2 * h * w)
    (h3 : m3 ≤ m2) (h4 : m4 ≤ m2) (h5 : m5 ≤ m2) (h6 : m6 ≤ m2) (h7 : m7 ≤ m2)
    (hGR : PWord95.GRep S w a0 n P0 W R1 A Am Gw.P0 Gw.W Gw.R1 Gw.A Gw.Am)
    (hTI : S1I.TIns h TW (DomQ.gQ S a0 n P0 W R1 A Am) Tw.P0 Tw.W Tw.R1 Tw.A Tw.Am)
    (lit : S1I.TLit TW w ⟨t2, t3, t4, t5, t6, t7⟩)
    (hl : ChainLink.LinkLen ⟨m2, m3, m4, m5, m6, m7⟩ ⟨t2, t3, t4, t5, t6, t7⟩)
    (b0 : ∀ i, ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).p0 i < 2 ^ (TW - 1))
    (bw : ∀ i, ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).wv i < 2 ^ (TW - 1))
    (br : ∀ i, ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).r1 i < 2 ^ (TW - 1))
    (ba : ∀ i, ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).av i < 2 ^ (TW - 1))
    (bm : ∀ i, ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).am i < 2 ^ (TW - 1))
    (hG : Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.CheckP.bodyGT h w b TW w t2 t3 t4 t5 t6 t7
      cu Gw Tw (fun ok _ => ok)) = true) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.CheckP.bodyGT h w b TW w t2 t3 t4 t5 t6 t7
        cu Gw Tw (fun _ F => F)) =
      [Layout.enc (2 ^ w) h m2 (ChainG.g2 h (DomQ.gQ S a0 n P0 W R1 A Am)),
       Layout.enc (2 ^ w) h m3 (ChainG.g3 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m4 (ChainG.g4 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m5 (ChainG.g5 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m6 (ChainG.g6 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m7 (ChainG.g7 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩)] ∧
    ChainG.GOK h w (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩ ∧
    Out95G.GBd h b (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩ := by
  have hG2 : Pilot.CheckP.bodyGT h w b TW w t2 t3 t4 t5 t6 t7 (cuW h w m2 m3 m4 m5 m6 m7) Gw Tw
      (fun ok _ => ok) = true :=
    (cstU_pk h w m2 m3 m4 m5 m6 m7 hlb (fun cu => Pilot.CheckP.bodyGT h w b TW w t2 t3 t4 t5 t6 t7 cu Gw Tw
      (fun ok _ => ok)) h3 h4 h5 h6 h7).symm.trans hG
  rw [bodyGT_ok] at hG2
  obtain ⟨hTC, -⟩ := ChainCXS.band_split hG2
  obtain ⟨hT, hC⟩ := ChainCXS.band_split hTC
  rw [tB_eq] at hT
  have tok := S1I.tok_of_S1 h TW w (DomQ.gQ S a0 n P0 W R1 A Am) ⟨t2, t3, t4, t5, t6, t7⟩ Tw.P0 Tw.W Tw.R1 Tw.A
    Tw.Am hTI lit (fun i _ => b0 i) (fun i _ => bw i) (fun i _ => br i) (fun i _ => ba i) (fun i _ => bm i) hT
  have ok := ChainLink.GOK_of_TOK h TW w (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩
    ⟨t2, t3, t4, t5, t6, t7⟩ hl tok
  have hout : Pilot.CheckP.bodyGT h w b TW w t2 t3 t4 t5 t6 t7 (cuW h w m2 m3 m4 m5 m6 m7) Gw Tw (fun _ F => F) =
      [Layout.enc (2 ^ w) h m2 (ChainG.g2 h (DomQ.gQ S a0 n P0 W R1 A Am)),
       Layout.enc (2 ^ w) h m3 (ChainG.g3 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m4 (ChainG.g4 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m5 (ChainG.g5 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m6 (ChainG.g6 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩),
       Layout.enc (2 ^ w) h m7 (ChainG.g7 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩)] := by
    rw [bodyGT_out, chainG_pc, hGR.p0, hGR.wv, hGR.r1, hGR.av, hGR.am, LayoutNat.enc_mul_cT,
      LayoutNat.enc_mul_cT]
    exact ChainG.chainG_spec h w hw hh _ (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩ (fun F => F)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ok
  have hck : Pilot.ChainH.chkWord (cuW h w m2 m3 m4 m5 m6 m7) h w b =
      Word.packed (2 * h * w) m2 (fun _ => LayoutNat.patChk h w b) :=
    Guard.one_mul_const (2 * h * w) m2 (Pilot.ChainH.patChk h w b)
  rw [hout, hck] at hC
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hC
  obtain ⟨c2, c3, c4, c5, c6, c7⟩ := hC
  have fit := gfit ok 0
  refine ⟨(cstU_pk h w m2 m3 m4 m5 m6 m7 hlb (fun cu => Pilot.CheckP.bodyGT h w b TW w t2 t3 t4 t5 t6 t7 cu Gw Tw
    (fun _ F => F)) h3 h4 h5 h6 h7).trans hout, ok, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact Bridge95.gchk_digits w h m2 m2 b hw hh hbw (le_refl _) (ChainG.g2 h (DomQ.gQ S a0 n P0 W R1 A Am))
      (fit 2 (by norm_num) (by norm_num)) c2
  · exact Bridge95.gchk_digits w h m3 m2 b hw hh hbw h3
      (ChainG.g3 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) (fit 3 (by norm_num) (by norm_num)) c3
  · exact Bridge95.gchk_digits w h m4 m2 b hw hh hbw h4
      (ChainG.g4 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) (fit 4 (by norm_num) (by norm_num)) c4
  · exact Bridge95.gchk_digits w h m5 m2 b hw hh hbw h5
      (ChainG.g5 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) (fit 5 (by norm_num) (by norm_num)) c5
  · exact Bridge95.gchk_digits w h m6 m2 b hw hh hbw h6
      (ChainG.g6 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) (fit 6 (by norm_num) (by norm_num)) c6
  · exact Bridge95.gchk_digits w h m7 m2 b hw hh hbw h7
      (ChainG.g7 h (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) (fit 7 (by norm_num) (by norm_num)) c7
theorem coord_wr {S : LinkG.Slot G h} {w : ℕ} {c : G → ℤ} {a0 n : ℕ} {P0 W R1 A Am : G → ℕ → ℕ}
    {s0 sw sr sa sm : Bool} {re : Pilot.Check95.WR} {V0 Vw Vr Va Vm : ℕ} (hre : re = ⟨V0, Vw, Vr, Va, Vm⟩)
    (H : PWord95.CoordRep S w c a0 n P0 W R1 A Am s0 sw sr sa sm V0 Vw Vr Va Vm) :
    PWord95.CoordRep S w c a0 n P0 W R1 A Am s0 sw sr sa sm re.P0 re.W re.R1 re.A re.Am := by
  subst hre
  exact H
theorem gq_ns (S : LinkG.Slot G h) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) :
    (DomQ.gQ S a0 n P0 W R1 A Am).n0 = n ∧ (DomQ.gQ S a0 n P0 W R1 A Am).nw = n + 1 ∧
      (DomQ.gQ S a0 n P0 W R1 A Am).nr = n ∧ (DomQ.gQ S a0 n P0 W R1 A Am).na = n ∧
      (DomQ.gQ S a0 n P0 W R1 A Am).nm = n + 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
end Gen
set_option maxHeartbeats 8000000 in
theorem ok23_eq (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) :
    Pilot.CheckP.bodyCX23 false 0 h w cs g re im (fun ok _ _ _ _ => ok) = ChainCXS.okOf23 false 0 h w g re im := by
  rw [ChainCXS.bodyCX23_eq ChainCXS.tw00]
  simp only [Pilot.ChainPX.chainCX23, Pilot.ChainPX.karaX, ChainUW.natStrict_eq]
set_option maxHeartbeats 8000000 in
theorem okA_eq (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) :
    Pilot.CheckP.bodyCX47 false 0 h w cs g re im V I (fun ok _ => ok) = ChainCXS.okOfA false 0 h w g re im := by
  rw [ChainCXS.bodyCX47_eq ChainCXS.tw00]
  simp only [Pilot.ChainPX.chainCX47, Pilot.ChainPX.karaX, Pilot.ChainPX.premul, ChainUW.natStrict_eq]
set_option maxHeartbeats 8000000 in
theorem okR_eq (h w : ℕ) (cs : Pilot.ChainH.CS) (neg : Bool) (x : Pilot.Check95.WR) :
    Pilot.CheckP.bodyR 0 h w cs neg x (fun ok _ => ok) = x.toList.all (fun v => Nat.ble 1 v) := by
  simp only [Pilot.CheckP.bodyR, Pilot.ChainPX.chainRc, ChainUW.natStrict_eq]
theorem box23_ok (h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyCX23 false 0 h w cs g re im
      (fun ok _ _ _ _ => ok)) = ChainCXS.okOf23 false 0 h w g re im := by
  rw [Bridge95.cstS_cps]
  exact ok23_eq h w _ g re im
theorem boxR_ok (h w m2 m3 m4 m5 m6 m7 : ℕ) (neg : Bool) (x : Pilot.Check95.WR) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyR 0 h w cs neg x (fun ok _ => ok)) =
      x.toList.all (fun v => Nat.ble 1 v) := by
  rw [Bridge95.cstS_cps]
  exact okR_eq h w _ neg x
theorem okA_pos {eis : Bool} {tau h w : ℕ} {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (kA : ChainCXS.okOfA eis tau h w g re im = true) : 1 ≤ re.A ∧ 1 ≤ im.A := by
  obtain ⟨kA1, _⟩ := ChainCXS.band_split kA
  obtain ⟨pAr, pAi⟩ := ChainCXS.band_split kA1
  exact ⟨Nat.le_of_ble_eq_true pAr, Nat.le_of_ble_eq_true pAi⟩
theorem x_posA {x : Pilot.Check95.WR} (hx : x.toList.all (fun v => Nat.ble 1 v) = true) : 1 ≤ x.A :=
  Nat.le_of_ble_eq_true (List.all_eq_true.mp hx x.A (by simp [Pilot.Check95.WR.toList]))
theorem wrA (a b c d e : ℕ) : (Pilot.Check95.WR.mk a b c d e).A = d := rfl
def trunc (p : Pilot.NodesPK.ParamsP) (d : ℕ → ℕ → ℕ → ℕ → ℤ) (j k l b : ℕ) : ℤ :=
  if 1 ≤ k ∧ k ≤ 7 ∧ l < BridgeP.lenP p k ∧ b < p.hs then d j k l b else 0
theorem trunc_eq {p : Pilot.NodesPK.ParamsP} {d : ℕ → ℕ → ℕ → ℕ → ℤ} {j k l b : ℕ} (h1 : 1 ≤ k) (h7 : k ≤ 7)
    (hl : l < BridgeP.lenP p k) (hb : b < p.hs) : trunc p d j k l b = d j k l b := by
  unfold trunc
  rw [if_pos ⟨h1, h7, hl, hb⟩]
theorem lanesOK_trunc {p : Pilot.NodesPK.ParamsP} {outs : List (List ℕ)} {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hslot : ∀ x < p.t.nc, p.slot.getD x 0 < p.hs)
    (len : outs.length = p.t.J)
    (one : ∀ j < p.t.J, ((outs.getD j []).getD 0 0 : ℤ) =
      (if p.pos1.getD j true then BridgeP.vOne p j (d j 1) else - BridgeP.vOne p j (d j 1)))
    (dig : ∀ j < p.t.J, ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ b < p.hs,
      (BridgeP.slotD p j ((outs.getD j []).getD (k - 1) 0) l b : ℤ) =
        d j k l b + (p.t.biasA j : ℤ) * 2 ^ (p.w.getD j 0 - 1))
    (top : ∀ j < p.t.J, ∀ k, 2 ≤ k → k ≤ 7 → (outs.getD j []).getD (k - 1) 0 < 2 ^ (p.lb.getD j 0 * BridgeP.lenP p k))
    (bnd : ∀ j < p.t.J, ∀ k, 1 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ b < p.hs,
      |d j k l b| < 2 ^ (p.w.getD j 0 - 2))
    (lane : ∀ k, 1 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ x < p.t.nc,
      (p.t.N : ℤ) * (BridgeP.cntP p k x (BridgeP.baseP p k + l) : ℤ) =
        ∑ j ∈ range p.t.J, p.t.kA j x * d j k l (p.slot.getD x 0))
    (low : ∀ k, 1 ≤ k → k ≤ 7 → ∀ x < p.t.nc, ∀ b < BridgeP.baseP p k, BridgeP.cntP p k x b = 0)
    (high1 : ∀ x < p.t.nc, ∀ b, p.a0 + p.n1 ≤ b → BridgeP.cntP p 1 x b = 0) :
    BridgeP.LanesOKP p outs (trunc p d) := by
  have hv : ∀ j, BridgeP.vOne p j (trunc p d j 1) = BridgeP.vOne p j (d j 1) := fun j => by
    unfold BridgeP.vOne
    refine Finset.sum_congr rfl (fun l hl => Finset.sum_congr rfl (fun b hb => ?_))
    have hl' : l < BridgeP.lenP p 1 := by
      unfold BridgeP.lenP
      rw [if_pos rfl]
      exact Finset.mem_range.mp hl
    rw [trunc_eq (le_refl 1) (by norm_num) hl' (Finset.mem_range.mp hb)]
  refine ⟨len, fun j hj => ?_, fun j hj k h2 h7 l hl b hb => ?_, top, fun j hj k l b => ?_,
    fun k h1 h7 l hl x hx => ?_, low, high1⟩
  · rw [hv j]
    exact one j hj
  · rw [trunc_eq (by omega) h7 hl hb]
    exact dig j hj k h2 h7 l hl b hb
  · by_cases hc : (1 ≤ k ∧ k ≤ 7 ∧ l < BridgeP.lenP p k ∧ b < p.hs)
    · unfold trunc
      rw [if_pos hc]
      exact bnd j hj k hc.1 hc.2.1 l hc.2.2.1 b hc.2.2.2
    · unfold trunc
      rw [if_neg hc, abs_zero]
      exact pow_pos (by norm_num) _
  · rw [lane k h1 h7 l hl x hx]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [trunc_eq h1 h7 hl (hslot x hx)]
end CutSound.BoxG
end
end
section
noncomputable section
namespace CutSound.CompG
open Finset CutSound.PDesc
def tabC (p : Pilot.NodesPK.ParamsP) : Pilot.NodesL.Tab := { p.t with sl := p.slot }
theorem tabC_relab {p : Pilot.NodesPK.ParamsP} {u : ℕ} (h : p.slot = p.t.sl.map (fun s => Nat.mod (u * s) p.hs)) :
    tabC p = S1DigQ.relabT p.t u p.hs := by
  unfold tabC S1DigQ.relabT
  rw [h]
  try rfl
theorem tabC_self {p : Pilot.NodesPK.ParamsP} (h : p.slot = p.t.sl) : tabC p = p.t := by
  unfold tabC
  rw [h]
  try rfl
structure TabFacts (q h : ℕ) (t : Pilot.NodesL.Tab) (kd : List ℕ) : Prop where
  res : ClassQ.resB t q = true
  mul : ClassQ.mulB t q h kd = true
  kds : ClassQ.kdB kd t.J = true
  chk : DomQ.chB t kd = true
  orth : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
    (fun j x => t.kA j x.val)
  dvd : q ∣ LogShort.wheel
section Dig
variable {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ}
def dQ (q : ℕ) [NeZero q] (h : ℕ) (t : Pilot.NodesL.Tab) (kd : List ℕ) (hR : ClassQ.resB t q = true)
    (hM : ClassQ.mulB t q h kd = true) (R M B a0 n : ℕ) (m : ChainG.Len) : ℕ → ℕ → ℕ → ℕ → ℤ :=
  LaneQ.compX h kd (fun j => OrdQD.irQ (ClassQ.slotQ t q h kd hR hM) (ClassQ.chq t j) a0 n
    (ChainLinkG.P0c (ClassQ.kq q) R B) (ChainLinkG.Wc (ClassQ.kq q) R B) (ChainLinkG.R1c (ClassQ.kq q) R B)
    (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (ChainLinkG.Amc (ClassQ.kq q) R M B))
    (LanePlan.pPlanQ t q h kd hR hM R M B a0 n m) m
def dT (q : ℕ) [NeZero q] (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (TF : TabFacts q D.hs t kd) :
    ℕ → ℕ → ℕ → ℕ → ℤ :=
  dQ q D.hs t kd TF.res TF.mul D.R D.M Node.cap D.a0 D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
abbrev gQD (q : ℕ) [NeZero q] (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (TF : TabFacts q D.hs t kd) :
    ChainG.GIn :=
  DomQ.gQ (ClassQ.slotQ t q D.hs kd TF.res TF.mul) D.a0 D.n (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap) (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)
theorem d_one (TF : TabFacts q D.hs t kd) {j : ℕ}
    (hk : kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ (kd.getD j 0 = 2 ∧ 1 ≤ j)) (l b : ℕ) :
    dT q D t kd TF j 1 l b = LinkG.prjc (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t j)
      (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (D.a0 + l) b := by
  unfold dT dQ LanePlan.pPlanQ
  exact One95.compX_one (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t) kd D.a0 D.n
    (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ hk l b
theorem d_r (TF : TabFacts q D.hs t kd) {j : ℕ} (hk : kd.getD j 0 = 0) (k l b : ℕ) :
    dT q D t kd TF j k l b = LaneQ.levR D.hs (OrdQD.irQ (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t j)
      D.a0 D.n (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l b := by
  unfold dT dQ LanePlan.pPlanQ
  exact congrFun (congrFun (congrFun (Out95G.compX_r (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t) kd
    D.a0 D.n (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ hk) k) l) b
theorem d_re (TF : TabFacts q D.hs t kd) {j : ℕ} (hk : kd.getD j 0 = 1) (k l b : ℕ) :
    dT q D t kd TF j k l b = LaneQ.levPr ⟨OrdQD.ctQ (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t j)
      (ClassQ.chq t (j + 1)) D.a0 (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap) (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap),
      LanePlan.aLev D.hs (-1) 0 D.n (D.n + 1) D.n D.n (D.n + 1) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
        (OrdQD.ctQ (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t j) (ClassQ.chq t (j + 1)) D.a0
          (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
          (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
          (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap))⟩ k l b := by
  unfold dT dQ LanePlan.pPlanQ
  exact congrFun (congrFun (congrFun (Out95G.compX_re (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t) kd
    D.a0 D.n (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ rfl hk) k) l) b
theorem d_im (TF : TabFacts q D.hs t kd) {i : ℕ} (hk : kd.getD (i + 1) 0 = 2) (hki : kd.getD i 0 = 1)
    (k l b : ℕ) :
    dT q D t kd TF (i + 1) k l b = LaneQ.levPi ⟨OrdQD.ctQ (ClassQ.slotQ t q D.hs kd TF.res TF.mul)
      (ClassQ.chq t i) (ClassQ.chq t (i + 1)) D.a0 (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap) (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap),
      LanePlan.aLev D.hs (-1) 0 D.n (D.n + 1) D.n D.n (D.n + 1) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
        (OrdQD.ctQ (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t i) (ClassQ.chq t (i + 1)) D.a0
          (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
          (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
          (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap))⟩ k l b := by
  unfold dT dQ LanePlan.pPlanQ
  exact congrFun (congrFun (congrFun (Out95G.compX_im (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t) kd
    D.a0 D.n (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ rfl hk hki) k) l) b
theorem d0_eq (TF : TabFacts q D.hs t kd) (hk0 : kd.getD 0 0 = 0) {k : ℕ} (h2 : 2 ≤ k) (h7 : k ≤ 7) (l b : ℕ) :
    dT q D t kd TF 0 k l b =
      ((Out95G.gk D.hs (gQD q D t kd TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l b : ℕ) : ℤ) := by
  have hc1 : ∀ x, ClassQ.chq t 0 x = 1 := DomQ.ch0_one TF.res TF.chk
  rw [d_r TF hk0 k l b, BoxG.irQ_toS (ClassQ.slotQ t q D.hs kd TF.res TF.mul) hc1 D.a0 D.n
    (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)]
  exact congrFun (congrFun (BoxG.levR_gk D.hs (gQD q D t kd TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k h2 h7) l) b
end Dig
structure CompOK (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (d : ℕ → ℕ → ℕ → ℕ → ℤ) (j : ℕ) :
    Prop where
  one : ((((p.outs o).getD j []).getD 0 0 : ℕ) : ℤ) =
    (if p.pos1.getD j true then BridgeP.vOne p j (d j 1) else - BridgeP.vOne p j (d j 1))
  dig : ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ b < p.hs,
    (BridgeP.slotD p j (((p.outs o).getD j []).getD (k - 1) 0) l b : ℤ) =
      d j k l b + (p.t.biasA j : ℤ) * 2 ^ (p.w.getD j 0 - 1)
  top : ∀ k, 2 ≤ k → k ≤ 7 → ((p.outs o).getD j []).getD (k - 1) 0 < 2 ^ (p.lb.getD j 0 * BridgeP.lenP p k)
  bnd : ∀ k, 1 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ b < p.hs, |d j k l b| < 2 ^ (p.w.getD j 0 - 2)
structure WordCtx {α : Type*} (q : ℕ) (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (pm : List (List ℕ))
    (ck : List (List (ℕ × ℕ × ℤ))) (cfg : S1DigQ.CfgT) (hh jj vv : α → ℕ) (R3 cap K : ℕ) (segs : List α)
    (hl ls : List ℕ) : Prop where
  TF : TabFacts q D.hs t kd
  TC : PWordG.TabCtx q t pm ck cfg
  WC : PWordG.WinCtx D.R D.M Node.cap D.a0 D.n D.lm D.p0 D.rt D.lo D.hi
  C : PWordG.FineCtx hh jj vv q R3 cap D.a0 D.lo D.hi D.n K cfg segs hl ls
  hR3 : 3 * D.R = R3
  hcap : Node.cap + 1 = cap
  N : NumOK D
structure JFacts (D : PDesc) (p : Pilot.NodesPK.ParamsP) (t : Pilot.NodesL.Tab) (kd : List ℕ) : Prop where
  hJ : p.t.J = t.J
  J0 : 0 < t.J
  k0 : kd.getD 0 0 = 0
  lb0 : p.lb.getD 0 0 = 2 * D.hs * D.wG
  w0 : p.w.getD 0 0 = D.wG
  b0 : p.t.biasA 0 = 0
  pos0 : p.pos1.getD 0 true = true
  lbj : ∀ j < t.J, 1 ≤ j → p.lb.getD j 0 = 2 * D.hs * D.w
  wj : ∀ j < t.J, 1 ≤ j → p.w.getD j 0 = D.w
  bj : ∀ j < t.J, 1 ≤ j → p.t.biasA j = 1
structure GInfo (q : ℕ) [NeZero q] (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (TF : TabFacts q D.hs t kd) :
    Prop where
  GB : Out95G.GBd D.hs D.bG (gQD q D t kd TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
  gs : ∀ r < 3, ∀ l b, ∑ x ∈ Finset.univ.filter (fun x : (ZMod q)ˣ => (ClassQ.slotQ t q D.hs kd TF.res TF.mul).sl x = b),
    PairTree.Pa (ClassQ.kq q) D.R Node.cap r x (D.a0 + l) < 2 ^ D.fsG
theorem zlt {a b : ℕ} {x : ℤ} (hx : x < 2 ^ a) (hab : a ≤ b) : x < 2 ^ b := by
  have h : (2:ℕ) ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have h' : (2:ℤ) ^ a ≤ 2 ^ b := by exact_mod_cast h
  exact lt_of_lt_of_le hx h'
theorem comp_fields {q : ℕ} {D : PDesc} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
    (X : PCtx q D p) {d : ℕ → ℕ → ℕ → ℕ → ℤ} {j : ℕ} {E : ℕ → ℕ → ℕ → ℤ}
    (hlbj : p.lb.getD j 0 = 2 * D.hs * D.w) (hwj : p.w.getD j 0 = D.w) (hbias : p.t.biasA j = 1)
    (hw2 : 2 ≤ D.w)
    (hL : ∀ k, 2 ≤ k → k ≤ 7 → ((p.outs o).getD j []).getD (k - 1) 0 =
      Layout.enc (2 ^ D.w) D.hs (LaneQ.mlk D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) (ChainR.bz D.w (E k)))
    (hE : ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < LaneQ.mlk D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k, ∀ s < D.hs,
      |E k l s| < 2 ^ (D.w - 2))
    (hd : ∀ k l b, d j k l b = E k l b) :
    (∀ k, 2 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ b < p.hs,
      (BridgeP.slotD p j (((p.outs o).getD j []).getD (k - 1) 0) l b : ℤ) =
        d j k l b + (p.t.biasA j : ℤ) * 2 ^ (p.w.getD j 0 - 1)) ∧
    (∀ k, 2 ≤ k → k ≤ 7 → ((p.outs o).getD j []).getD (k - 1) 0 < 2 ^ (p.lb.getD j 0 * BridgeP.lenP p k)) ∧
    (∀ k, 2 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ b < p.hs, |d j k l b| < 2 ^ (p.w.getD j 0 - 2)) := by
  refine ⟨fun k h2 h7 l hl b hb => ?_, fun k h2 h7 => ?_, fun k h2 h7 l hl b hb => ?_⟩
  · rw [lenP_eq X (by omega) h7] at hl
    obtain ⟨hdg, -⟩ := Out95G.dig_lev hlbj X.phs hwj hw2 (E k) (hE k h2 h7)
    rw [hL k h2 h7, hdg l hl b hb, hd, hbias, hwj, Nat.cast_one, one_mul]
  · obtain ⟨-, htop⟩ := Out95G.dig_lev hlbj X.phs hwj hw2 (E k) (hE k h2 h7)
    rw [hL k h2 h7, lenP_eq X (by omega) h7]
    exact htop
  · rw [lenP_eq X (by omega) h7] at hl
    rw [hd, hwj]
    exact hE k h2 h7 l hl b (by rw [← X.phs]; exact hb)
section Comp
variable {α : Type*} {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ}
  {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} {hh jj vv : α → ℕ} {R3 cap K : ℕ}
  {segs : List α} {hl ls : List ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
theorem one_lt (TF : TabFacts q D.hs t kd)
    (gs : ∀ r < 3, ∀ l b, ∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (ClassQ.slotQ t q D.hs kd TF.res TF.mul).sl x = b),
      PairTree.Pa (ClassQ.kq q) D.R Node.cap r x (D.a0 + l) < 2 ^ D.fsG)
    {j : ℕ} (hj : j < t.J) (hk : kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ (kd.getD j 0 = 2 ∧ 1 ≤ j)) (l b : ℕ) :
    |dT q D t kd TF j 1 l b| < 3 * 2 ^ D.fsG := by
  rw [d_one TF hk l b]
  have h1 := DomQ.prj_le (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (DomQ.chq_abs TF.res TF.chk hj)
    (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (D.a0 + l) b
  have hs : ∑ x ∈ Finset.univ.filter (fun x : (ZMod q)ˣ => (ClassQ.slotQ t q D.hs kd TF.res TF.mul).sl x = b),
      ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1 x (D.a0 + l) < 3 * 2 ^ D.fsG := by
    simp only [PArr.fk1_pa, Finset.sum_add_distrib]
    have a0 := gs 0 (by norm_num) l b
    have a1 := gs 1 (by norm_num) l b
    have a2 := gs 2 (by norm_num) l b
    omega
  have hs' : ((∑ x ∈ Finset.univ.filter (fun x : (ZMod q)ˣ => (ClassQ.slotQ t q D.hs kd TF.res TF.mul).sl x = b),
      ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1 x (D.a0 + l) : ℕ) : ℤ) < 3 * 2 ^ D.fsG := by
    exact_mod_cast hs
  exact lt_of_le_of_lt h1 hs'
theorem one_lt' (TF : TabFacts q D.hs t kd)
    (gs : ∀ r < 3, ∀ l b, ∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (ClassQ.slotQ t q D.hs kd TF.res TF.mul).sl x = b),
      PairTree.Pa (ClassQ.kq q) D.R Node.cap r x (D.a0 + l) < 2 ^ D.fsG)
    {j w : ℕ} (hj : j < t.J) (hk : kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ (kd.getD j 0 = 2 ∧ 1 ≤ j))
    (h3 : 3 * 2 ^ D.fsG ≤ 2 ^ (w - 2)) (l b : ℕ) :
    |dT q D t kd TF j 1 l b| < 2 ^ (w - 2) := by
  have e := one_lt TF gs hj hk l b
  have h3' : ((3 * 2 ^ D.fsG : ℕ) : ℤ) ≤ ((2 ^ (w - 2) : ℕ) : ℤ) := by exact_mod_cast h3
  push_cast at h3'
  exact lt_of_lt_of_le e h3'
set_option maxHeartbeats 4000000 in
theorem g_ok (W : WordCtx q D t kd pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : JFacts D p t kd) {us : List ℕ} (T : PWordG.FineT hh jj vv q R3 cap D.ft cfg us segs)
    (hp : ((List.range t.nc).map (fun x => S1DigQ.rowI q (t.res.getD x 0))).Perm us)
    {i0 pre0 F0 FT : ℕ}
    (hO : (p.outs o).getD 0 [] = (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstU D.hs D.wG D.m2 D.m3 D.m4 D.m5
      D.m6 D.m7 (fun cu => Pilot.CheckP.bodyGT D.hs D.wG D.bG D.TW D.wG D.t2 D.t3 D.t4 D.t5 D.t6 D.t7 cu
        (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun _ F => F)))
    (hE1 : o.getD 1 ⟨0, 0, 0, 0, 0⟩ = ⟨Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 0 0 true [F0],
      Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 1 0 true [F0],
      Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 2 0 true [F0],
      Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 3 0 true [F0],
      Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 4 0 true [F0]⟩)
    (hE0 : o.getD 0 ⟨0, 0, 0, 0, 0⟩ = ⟨Pilot.Words9.kind D.ft D.n D.lm 0 FT, Pilot.Words9.kind D.ft D.n D.lm 1 FT,
      Pilot.Words9.kind D.ft D.n D.lm 2 FT, Pilot.Words9.kind D.ft D.n D.lm 3 FT,
      Pilot.Words9.kind D.ft D.n D.lm 4 FT⟩)
    (hpm : pm.getD 0 [] = [i0]) (hic : i0 < cfg.length)
    (hpt : (cfg.getD i0 (0, 0, 0, 0, 0, [])).1 = D.hs ∧ (cfg.getD i0 (0, 0, 0, 0, 0, [])).2.1 = D.wG ∧
      (cfg.getD i0 (0, 0, 0, 0, 0, [])).2.2.1 = D.fsG ∧ (cfg.getD i0 (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 0)
    (hneg : ∀ e ∈ S1DigQ.ent cfg i0, e.2.2 = false) (hpre : SegQ.cfgWQ (cfg.take i0) = pre0)
    (hF0 : F0 = Pilot.WordsP.catS D.lbG K (Pilot.WordsP.leavesH D.a0 pre0 D.hs D.wG D.lo hl ls))
    (hlw : SegQ.cfgWQ cfg = D.lw)
    (hFT : FT = Pilot.WordsP.catS D.ft K (Pilot.WordsP.leavesT D.a0 D.lw D.ft D.lo hl ls))
    (lit : S1I.TLit D.TW D.wG ⟨D.t2, D.t3, D.t4, D.t5, D.t6, D.t7⟩)
    (hlk : ChainLink.LinkLen ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ ⟨D.t2, D.t3, D.t4, D.t5, D.t6, D.t7⟩)
    (hG : Pilot.ChainH.cstU D.hs D.wG D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cu => Pilot.CheckP.bodyGT D.hs D.wG D.bG
      D.TW D.wG D.t2 D.t3 D.t4 D.t5 D.t6 D.t7 cu (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩)
        (fun ok _ => ok)) = true) :
    CompOK p o (dT q D t kd W.TF) 0 ∧ GInfo q D t kd W.TF := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have hc1 : ∀ x, ClassQ.chq t 0 x = 1 := DomQ.ch0_one W.TF.res W.TF.chk
  have hS : ∀ u, (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul).sl u = ClassQ.slq t u := fun u => rfl
  have GR := BoxG.grep_wr hE1 (PWordG.gW (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) W.TC hS W.WC W.C W.hR3
    W.hcap JF.J0 hpm hc1 hic hpt hneg hpre hlbG hF0 true)
  have TI := BoxG.tins_wr hE0 (PWordG.tinsW (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) W.TF.res hp W.TC.dvd
    W.TC.odd W.WC W.C T W.hR3 W.hcap hTW ft0 hlw hFT)
  have fitT := PWordG.fitT_of W.C T
  have htpa : ∀ r < 3, ∀ i, PArr.TPa (ClassQ.kq q) D.R Node.cap r i < 2 ^ D.ft := fun r hr i =>
    PWordG.tpaG W.TF.res hp W.TC.dvd W.TC.odd W.WC W.hR3 W.hcap fitT hr i
  have hloM := W.WC.mlo
  have hhiM := W.WC.mhi
  have hX0 : 0 < 2 ^ D.ft := Nat.two_pow_pos _
  have b0 : ∀ i, ChainLink.tot D.hs (gQD q D t kd W.TF).p0 i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).p0 i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_p0, PArr.tot_p0]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    omega
  have bw : ∀ i, ChainLink.tot D.hs (gQD q D t kd W.TF).wv i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).wv i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_wv, PArr.tot_wc]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    have b := htpa 1 (by norm_num) (D.a0 + i)
    have c : (if 1 ≤ D.a0 + i then PArr.TPa (ClassQ.kq q) D.R Node.cap 2 (D.a0 + i - 1) else 0) < 2 ^ D.ft := by
      split_ifs
      · exact htpa 2 (by norm_num) _
      · exact hX0
    omega
  have br : ∀ i, ChainLink.tot D.hs (gQD q D t kd W.TF).r1 i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).r1 i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_r1, PArr.tot_r1]
    have a := htpa 1 (by norm_num) (D.a0 + i)
    have b := htpa 2 (by norm_num) (D.a0 + i)
    omega
  have ba : ∀ i, ChainLink.tot D.hs (gQD q D t kd W.TF).av i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).av i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_av, PArr.tot_fk1]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    have b := htpa 1 (by norm_num) (D.a0 + i)
    have c := htpa 2 (by norm_num) (D.a0 + i)
    omega
  have bm : ∀ i, ChainLink.tot D.hs (gQD q D t kd W.TF).am i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).am i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_am, PArr.tot_amc (ClassQ.kq q) R0 hloM hhiM]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    have b := htpa 1 (by norm_num) (D.a0 + i)
    have c1 : (if D.a0 + i < D.a0 + D.lm then PArr.TPa (ClassQ.kq q) D.R Node.cap 2 (D.a0 + i) else 0) <
        2 ^ D.ft := by
      split_ifs
      · exact htpa 2 (by norm_num) _
      · exact hX0
    have c2 : (if D.a0 + D.lm + 1 ≤ D.a0 + i then PArr.TPa (ClassQ.kq q) D.R Node.cap 2 (D.a0 + i - 1) else 0) <
        2 ^ D.ft := by
      split_ifs
      · exact htpa 2 (by norm_num) _
      · exact hX0
    omega
  obtain ⟨hout, ok, GB⟩ := BoxG.gbox (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) (w := D.wG) (b := D.bG)
    (TW := D.TW) (a0 := D.a0) (n := D.n) (m2 := D.m2) (m3 := D.m3) (m4 := D.m4) (m5 := D.m5) (m6 := D.m6)
    (m7 := D.m7) (t2 := D.t2) (t3 := D.t3) (t4 := D.t4) (t5 := D.t5) (t6 := D.t6) (t7 := D.t7) (by omega) hs0
    (by omega) hlbG2 o3 o4 (by omega) (by omega) (by omega) GR TI lit hlk b0 bw br ba bm hG
  have fit := BoxG.gfit ok D.n
  have gsl : ∀ r < 3, ∀ l b, ∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul).sl x = b),
      PairTree.Pa (ClassQ.kq q) D.R Node.cap r x (D.a0 + l) < 2 ^ D.fsG := fun r hr l b =>
    PWordG.gslG (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) W.TC hS W.WC W.hR3 W.hcap JF.J0 hpm hc1
      (PWordG.partOk_of W.C (PWordG.part_of hic hpt)) hneg (PWordG.c64_of W.C (PWordG.part_of hic hpt)) hr l b
  have hA0 : ((p.outs o).getD 0 []).getD 0 0 = (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO).trans rfl
  refine ⟨⟨?_, fun k h2 h7 l hl b hb => ?_, fun k h2 h7 => ?_, fun k h1 h7 l hl b hb => ?_⟩, ⟨GB, gsl⟩⟩
  ·
    have hV0 := congrArg (Nat.cast : ℕ → ℤ) GR.av
    rw [PWord95.enc_natCast] at hV0
    have hV := hV0.trans (ChainC.sgv_true _).symm
    rw [hA0, JF.pos0]
    exact One95.one_of X.pn1 X.phs JF.w0 JF.lb0 hV (fun l b _ => by
      rw [d_one W.TF (j := 0) (Or.inl JF.k0) l b, PWord95.prjc_one (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) hc1])
  · rw [lenP_eq X (by omega) h7] at hl
    obtain ⟨hdig, -⟩ := Out95G.slotD_enc (p := p) (j := 0) (h := D.hs) (w := D.wG)
      (n := LaneQ.mlk D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) JF.lb0 X.phs JF.w0
      (Out95G.gk D.hs (gQD q D t kd W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) (fit k h2 h7)
    rw [hO, hout, BoxG.g_get D.hs D.wG D.n D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 _ (gQD q D t kd W.TF) k h2 h7,
      hdig l hl b hb, d0_eq W.TF JF.k0 h2 h7 l b, JF.b0, Nat.cast_zero, zero_mul, add_zero]
  · rw [hO, hout, BoxG.g_get D.hs D.wG D.n D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 _ (gQD q D t kd W.TF) k h2 h7,
      lenP_eq X (by omega) h7]
    exact (Out95G.slotD_enc (p := p) (j := 0) (h := D.hs) (w := D.wG)
      (n := LaneQ.mlk D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) JF.lb0 X.phs JF.w0
      (Out95G.gk D.hs (gQD q D t kd W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) (fit k h2 h7)).2
  · rw [JF.w0]
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have hk1 : k = 1 := by omega
      subst hk1
      exact one_lt' W.TF gsl JF.J0 (Or.inl JF.k0) fsG0 l b
    · rw [lenP_eq X h1 h7] at hl
      rw [d0_eq W.TF JF.k0 hk h7 l b]
      have g := Out95G.gb_k GB k hk h7 l (by interval_cases k <;> exact hl) b (by rw [← X.phs]; exact hb)
      have g' : ((Out95G.gk D.hs (gQD q D t kd W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l b : ℕ) : ℤ) <
          2 ^ D.bG := by
        exact_mod_cast g
      have g0 : (0:ℤ) ≤ ((Out95G.gk D.hs (gQD q D t kd W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l b : ℕ) : ℤ) :=
        Nat.cast_nonneg _
      rw [abs_of_nonneg g0]
      exact zlt g' (by omega)
set_option maxHeartbeats 4000000 in
theorem pair_ok (W : WordCtx q D t kd pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : JFacts D p t kd) (GI : GInfo q D t kd W.TF) {j e e' i i' pre pre' F F' : ℕ} {g : Pilot.CheckP.CXSg}
    (hO : (p.outs o).getD j [] = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL
      (Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D.hs D.w cs g
        (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))))
    (hO' : (p.outs o).getD (j + 1) [] = (o.getD e' ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL
      (Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D.hs D.w cs g
        (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))))
    (hE : o.getD e ⟨0, 0, 0, 0, 0⟩ = ⟨Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 0 1 g.P0r [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 1 1 g.Wr [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 2 1 g.Rr [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 3 1 g.Ar [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 4 1 g.Mr [F]⟩)
    (hE' : o.getD e' ⟨0, 0, 0, 0, 0⟩ = ⟨Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 0 1 g.P0i [F'],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 1 1 g.Wi [F'],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 2 1 g.Ri [F'],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 3 1 g.Ai [F'],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 4 1 g.Mi [F']⟩)
    (hj : j + 1 < t.J) (h1j : 1 ≤ j) (hk : kd.getD j 0 = 1) (hk' : kd.getD (j + 1) 0 = 2)
    (hpm : pm.getD j [] = [i]) (hic : i < cfg.length)
    (hpt : (cfg.getD i (0, 0, 0, 0, 0, [])).1 = D.hs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.1 = D.w ∧
      (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.1 = D.fs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 1)
    (hpre : SegQ.cfgWQ (cfg.take i) = pre)
    (hF : F = Pilot.WordsP.catS D.lb K (Pilot.WordsP.leavesH D.a0 pre D.hs D.w D.lo hl ls))
    (hpm' : pm.getD (j + 1) [] = [i']) (hic' : i' < cfg.length)
    (hpt' : (cfg.getD i' (0, 0, 0, 0, 0, [])).1 = D.hs ∧ (cfg.getD i' (0, 0, 0, 0, 0, [])).2.1 = D.w ∧
      (cfg.getD i' (0, 0, 0, 0, 0, [])).2.2.1 = D.fs ∧ (cfg.getD i' (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 1)
    (hpre' : SegQ.cfgWQ (cfg.take i') = pre')
    (hF' : F' = Pilot.WordsP.catS D.lb K (Pilot.WordsP.leavesH D.a0 pre' D.hs D.w D.lo hl ls))
    (b23 : Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyCX23 false 0 D.hs D.w
      cs g (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) (fun ok _ _ _ _ => ok)) = true)
    {cs : Pilot.ChainH.CS} {V I : ℕ}
    (bA : Pilot.CheckP.bodyCX47 false 0 D.hs D.w cs g (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) V I
      (fun ok _ => ok) = true)
    (hpos : p.pos1.getD j true = g.Ar) (hpos' : p.pos1.getD (j + 1) true = g.Ai) :
    CompOK p o (dT q D t kd W.TF) j ∧ CompOK p o (dT q D t kd W.TF) (j + 1) := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have hS : ∀ u, (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul).sl u = ClassQ.slq t u := fun u => rfl
  have hj0 : j < t.J := by omega
  have Hr := BoxG.coord_wr hE (PWordG.coordW (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) W.TC hS W.WC W.C W.hR3
    W.hcap hj0 hpm hic hpt hpre hlb hF g.P0r g.Wr g.Rr g.Ar g.Mr)
  have Hi := BoxG.coord_wr hE' (PWordG.coordW (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) W.TC hS W.WC W.C W.hR3
    W.hcap hj hpm' hic' hpt' hpre' hlb hF' g.P0i g.Wi g.Ri g.Ai g.Mi)
  have k23 : ChainCXS.okOf23 false 0 D.hs D.w g (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) = true :=
    (BoxG.box23_ok D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 g (o.getD e ⟨0, 0, 0, 0, 0⟩)
      (o.getD e' ⟨0, 0, 0, 0, 0⟩)).symm.trans b23
  have kA : ChainCXS.okOfA false 0 D.hs D.w g (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) = true :=
    (BoxG.okA_eq D.hs D.w cs g (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) V I).symm.trans bA
  have hpnb : ∀ x, ChainCXS.pnb false (ClassQ.chq t j x) (ClassQ.chq t (j + 1) x) 1 := fun x =>
    DomQ.pnb_gauss W.TF.res W.TF.chk hj0 hk x
  have hcx := Out95G.cx_words (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) (w := D.w) (b := D.bG) (a0 := D.a0)
    (n := D.n) w2 (by omega) hs0 hlb2 D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 o3 o4 o5 o6 o7 o75 hpnb (g := g)
    (re := o.getD e ⟨0, 0, 0, 0, 0⟩) (im := o.getD e' ⟨0, 0, 0, 0, 0⟩) Hr Hi k23 kA GI.GB
  have L1 := hO.trans (congrArg (List.cons (o.getD e ⟨0, 0, 0, 0, 0⟩).A)
    ((congrArg Pilot.NodesPK.evenL hcx).trans (ChainCXS.evenL_cx D.hs D.w _ _)))
  have L2 := hO'.trans (congrArg (List.cons (o.getD e' ⟨0, 0, 0, 0, 0⟩).A)
    ((congrArg Pilot.NodesPK.oddL hcx).trans (ChainCXS.oddL_cx D.hs D.w _ _)))
  obtain ⟨n0, nw, nr, na, nm⟩ := BoxG.gq_ns (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) D.a0 D.n
    (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)
  obtain ⟨dp, dw, dr, da, dm⟩ := DomQ.ndom_ctQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) hpnb D.a0 D.n
    (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)
  have B := Out95G.pair_bnd (LanePlan.aLev_achain D.hs (-1) 0 D.n (D.n + 1) D.n D.n (D.n + 1)
    ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ (OrdQD.ctQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) (ClassQ.chq t j)
      (ClassQ.chq t (j + 1)) D.a0 (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap) (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)))
    n0 nw nr na nm dp dw dr da dm
  have hlev : ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < LaneQ.mlk D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k, ∀ s < D.hs,
      |LaneQ.levPr ⟨OrdQD.ctQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) (ClassQ.chq t j) (ClassQ.chq t (j + 1))
        D.a0 (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
        (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
        (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap),
        LanePlan.aLev D.hs (-1) 0 D.n (D.n + 1) D.n D.n (D.n + 1) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
          (OrdQD.ctQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) (ClassQ.chq t j) (ClassQ.chq t (j + 1)) D.a0
            (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
            (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
            (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap))⟩ k l s| < 2 ^ (D.w - 2) ∧
      |LaneQ.levPi ⟨OrdQD.ctQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) (ClassQ.chq t j) (ClassQ.chq t (j + 1))
        D.a0 (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
        (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
        (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap),
        LanePlan.aLev D.hs (-1) 0 D.n (D.n + 1) D.n D.n (D.n + 1) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
          (OrdQD.ctQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) (ClassQ.chq t j) (ClassQ.chq t (j + 1)) D.a0
            (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
            (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
            (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap))⟩ k l s| < 2 ^ (D.w - 2) := by
    intro k h2 h7 l hl s hs
    have gk := Out95G.gb_k GI.GB k h2 h7 l (by interval_cases k <;> exact hl) s hs
    obtain ⟨b1, b2⟩ := B k h2 h7 l s
    have g' : ((Out95G.gk D.hs (gQD q D t kd W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l s : ℕ) : ℤ) <
        2 ^ D.bG := by
      exact_mod_cast gk
    exact ⟨zlt (lt_of_le_of_lt b1 g') (by omega), zlt (lt_of_le_of_lt b2 g') (by omega)⟩
  have hjp : j < t.J := hj0
  have F1 := comp_fields (o := o) X (d := dT q D t kd W.TF) (j := j) (JF.lbj j hjp h1j) (JF.wj j hjp h1j)
    (JF.bj j hjp h1j) (by omega)
    (fun k h2 h7 => by rw [L1]; exact Out95G.cxR_get D.hs D.w D.n _ _ _ _ k h2 h7)
    (fun k h2 h7 l hl s hs => (hlev k h2 h7 l hl s hs).1) (fun k l b => d_re W.TF hk k l b)
  have F2 := comp_fields (o := o) X (d := dT q D t kd W.TF) (j := j + 1) (JF.lbj (j + 1) hj (by omega))
    (JF.wj (j + 1) hj (by omega)) (JF.bj (j + 1) hj (by omega)) (by omega)
    (fun k h2 h7 => by rw [L2]; exact Out95G.cxI_get D.hs D.w D.n _ _ _ _ k h2 h7)
    (fun k h2 h7 l hl s hs => (hlev k h2 h7 l hl s hs).2) (fun k l b => d_im W.TF hk' hk k l b)
  obtain ⟨pAr, pAi⟩ := BoxG.okA_pos kA
  have hA1 : ((p.outs o).getD j []).getD 0 0 = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO).trans rfl
  have hA2 : ((p.outs o).getD (j + 1) []).getD 0 0 = (o.getD e' ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO').trans rfl
  refine ⟨⟨?_, F1.1, F1.2.1, fun k h1 h7 l hl b hb => ?_⟩, ⟨?_, F2.1, F2.2.1, fun k h1 h7 l hl b hb => ?_⟩⟩
  · rw [hA1, hpos]
    exact One95.one_of X.pn1 X.phs (JF.wj j hjp h1j) (JF.lbj j hjp h1j) (Hr.av pAr)
      (fun l b _ => (d_one W.TF (Or.inr (Or.inl hk)) l b).symm)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [JF.wj j hjp h1j]
      exact one_lt' W.TF GI.gs hjp (Or.inr (Or.inl hk)) fsG1 l b
    · exact F1.2.2 k hk2 h7 l hl b hb
  · rw [hA2, hpos']
    exact One95.one_of X.pn1 X.phs (JF.wj (j + 1) hj (by omega)) (JF.lbj (j + 1) hj (by omega)) (Hi.av pAi)
      (fun l b _ => (d_one W.TF (Or.inr (Or.inr ⟨hk', by omega⟩)) l b).symm)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [JF.wj (j + 1) hj (by omega)]
      exact one_lt' W.TF GI.gs hj (Or.inr (Or.inr ⟨hk', by omega⟩)) fsG1 l b
    · exact F2.2.2 k hk2 h7 l hl b hb
set_option maxHeartbeats 4000000 in
theorem real_ok (W : WordCtx q D t kd pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : JFacts D p t kd) (GI : GInfo q D t kd W.TF) {j e i pre F : ℕ} {s0 sw sr sa sm : Bool}
    (hO : (p.outs o).getD j [] = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6
      D.m7 (fun cs => Pilot.CheckP.bodyR 0 D.hs D.w cs false (o.getD e ⟨0, 0, 0, 0, 0⟩)
        (fun _ F => Pilot.CheckP.fixR cs sm sa F)))
    (hE : o.getD e ⟨0, 0, 0, 0, 0⟩ = ⟨Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 0 1 s0 [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 1 1 sw [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 2 1 sr [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 3 1 sa [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 4 1 sm [F]⟩)
    (hsx : Pilot.ChainH.sx s0 sw = true)
    (hj : j < t.J) (h1j : 1 ≤ j) (hk : kd.getD j 0 = 0)
    (hpm : pm.getD j [] = [i]) (hic : i < cfg.length)
    (hpt : (cfg.getD i (0, 0, 0, 0, 0, [])).1 = D.hs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.1 = D.w ∧
      (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.1 = D.fs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 1)
    (hpre : SegQ.cfgWQ (cfg.take i) = pre)
    (hF : F = Pilot.WordsP.catS D.lb K (Pilot.WordsP.leavesH D.a0 pre D.hs D.w D.lo hl ls))
    (hx : Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyR 0 D.hs D.w cs false
      (o.getD e ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true)
    (hpos : p.pos1.getD j true = sa) :
    CompOK p o (dT q D t kd W.TF) j := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have hS : ∀ u, (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul).sl u = ClassQ.slq t u := fun u => rfl
  have H := BoxG.coord_wr hE (PWordG.coordW (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) W.TC hS W.WC W.C W.hR3
    W.hcap hj hpm hic hpt hpre hlb hF s0 sw sr sa sm)
  have px : (o.getD e ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true :=
    (BoxG.boxR_ok D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 false (o.getD e ⟨0, 0, 0, 0, 0⟩)).symm.trans hx
  have hrw := Out95G.r_words (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) (w := D.w) (b := D.bG) (a0 := D.a0)
    (n := D.n) w2 (by omega) hs0 hlb2 D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 o3 o4 o5 o6 o7 o75
    (DomQ.chq_abs W.TF.res W.TF.chk hj) hsx H px GI.GB
  have L := hO.trans (congrArg (List.cons (o.getD e ⟨0, 0, 0, 0, 0⟩).A) hrw)
  have RB := Out95G.real_dom (h := D.hs) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
    (DomQ.domIn_irQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) (DomQ.chq_abs W.TF.res W.TF.chk hj) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap))
  have F1 := comp_fields (o := o) X (d := dT q D t kd W.TF) (j := j) (JF.lbj j hj h1j) (JF.wj j hj h1j)
    (JF.bj j hj h1j) (by omega)
    (fun k h2 h7 => by rw [L]; exact Out95G.r_get D.hs D.w D.n _ _ _ k h2 h7)
    (fun k h2 h7 l hl s hs => by
      have gk := Out95G.gb_k GI.GB k h2 h7 l (by interval_cases k <;> exact hl) s hs
      have g' : ((Out95G.gk D.hs (gQD q D t kd W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l s : ℕ) : ℤ) <
          2 ^ D.bG := by
        exact_mod_cast gk
      exact zlt (lt_of_le_of_lt (RB k h2 h7 l s) g') (by omega))
    (fun k l b => d_r W.TF hk k l b)
  have hA1 : ((p.outs o).getD j []).getD 0 0 = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO).trans rfl
  refine ⟨?_, F1.1, F1.2.1, fun k h1 h7 l hl b hb => ?_⟩
  · rw [hA1, hpos]
    exact One95.one_of X.pn1 X.phs (JF.wj j hj h1j) (JF.lbj j hj h1j) (H.av (BoxG.x_posA px))
      (fun l b _ => (d_one W.TF (Or.inl hk) l b).symm)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [JF.wj j hj h1j]
      exact one_lt' W.TF GI.gs hj (Or.inl hk) fsG1 l b
    · exact F1.2.2 k hk2 h7 l hl b hb
end Comp
section Cert
variable {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ} {p : Pilot.NodesPK.ParamsP}
  {o : List Pilot.Check95.WR}
theorem lane_of (X : PCtx q D p) (N : NumOK D) (TF : TabFacts q D.hs t kd) (htc : tabC p = t)
    (WC : PWordG.WinCtx D.R D.M Node.cap D.a0 D.n D.lm D.p0 D.rt D.lo D.hi) :
    ∀ k, 1 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ x < p.t.nc,
      (p.t.N : ℤ) * (BridgeP.cntP p k x (BridgeP.baseP p k + l) : ℤ) =
        ∑ j ∈ range p.t.J, p.t.kA j x * dT q D t kd TF j k l (p.slot.getD x 0) := by
  subst htc
  intro k hk1 hk7 l hl x hx
  rw [lenP_eq X hk1 hk7] at hl
  rw [baseP_eq X hk1 hk7, cntP_eq X]
  exact LanePlan.laneTabC TF.dvd TF.res TF.mul TF.kds TF.orth WC.R0 WC.clo WC.chi WC.a01
    (m := ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩) N.o3 N.o4 N.o5 N.o6 N.o75 ⟨x, hx⟩ hk1 hk7 l hl
theorem lowCert_of (X : PCtx q D p) (N : NumOK D) (TF : TabFacts q D.hs t kd) (htc : tabC p = t)
    (WC : PWordG.WinCtx D.R D.M Node.cap D.a0 D.n D.lm D.p0 D.rt D.lo D.hi) {Dl : ℕ}
    (hL25 : q ∈ LogShort.L25) (lc : LongCert q Dl) (hN : BridgeP.NodeSoundP p o Dl)
    (hslot : ∀ x < p.t.nc, p.slot.getD x 0 < p.hs) (hlen : (p.outs o).length = p.t.J)
    (hC : ∀ j < p.t.J, CompOK p o (dT q D t kd TF) j) : LowCert q := by
  have e := X.pq
  have hl : BridgeP.LanesOKP p (p.outs o) (BoxG.trunc p (dT q D t kd TF)) :=
    BoxG.lanesOK_trunc hslot hlen (fun j hj => (hC j hj).one) (fun j hj => (hC j hj).dig) (fun j hj => (hC j hj).top)
      (fun j hj => (hC j hj).bnd) (lane_of X N TF htc WC)
      (fun k hk1 hk7 x hx b hb => by
        rw [baseP_eq X hk1 hk7] at hb
        rw [cntP_eq X]
        subst htc
        exact One95.low_of (q := q) TF.dvd TF.res WC.cov hk1 hk7 hx hb)
      (fun x hx b hb => by
        have hb' : D.a0 + D.n ≤ b := by rw [← X.pa0, ← X.pn1]; exact hb
        rw [cntP_eq X]
        subst htc
        exact One95.high1_of (q := q) TF.dvd TF.res WC.cov hx hb')
  have hcov : S1I.Cover p.R Node.cap p.a0 p.n := by
    rw [X.pR, X.pa0, X.pn]
    exact WC.cov
  have hR : 0 < p.R := by rw [X.pR]; exact N.R0
  rw [← e]
  exact BridgeP.lowCert_of_nodeSoundP (by rw [e]; exact hL25) hR (by rw [e]; exact lc) hN hcov hl
end Cert
end CutSound.CompG
end
end
section
namespace Pilot.Nd95
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5PF012 : {v : Nat // v = cstL2 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    bodyPF false 0 9 27 cs ⟨false, true, true, false, false, true, false, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q95.wr 7) (Pilot.Q95.wr 8) fun ok a1 a2 a3 =>
    recB2 0 243979776 (ok && fitW 243979776 [a1, a2, a3]) 0 [a1, a2, a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5PF012 : ckTop 731939328 xC5PF012.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5PG012V : {v : Nat // v = cstL2 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    bodyPG false 0 9 27 cs ⟨false, true, true, false, false, true, false, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q95.wr 7) (Pilot.Q95.wr 8) fun ok a1 a2 a3 =>
    combV false cs (xsgOf false 0 ⟨false, true, true, false, false, true, false, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩)
      (fldAt 0 243979776 xC5PF012.val) (fldAt 243979776 243979776 xC5PF012.val) (fldAt 487959552 243979776 xC5PF012.val) a1 a2 a3 fun vr2 vi2 =>
    recB2 0 243979779 (ok && fitW 243979779 [vr2, vi2]) 0 [vr2, vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5PG012V : ckTop 487959558 xC5PG012V.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L2x : {v : Nat // v = cstL2 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    withChk 50145228 true (extW 486 9 27 51585 [450431, 450431] (bias2 cs [(fldAt 0 243979779 xC5PG012V.val), (fldAt 243979779 243979779 xC5PG012V.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L2x : ckTop 50145228 xC5L2x.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L3 : {v : Nat // v = cstL3 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    bodyC3 false 0 9 27 cs ⟨false, true, true, false, false, true, false, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q95.wr 7) (Pilot.Q95.wr 8)
      (fldAt 0 243979779 xC5PG012V.val) (fldAt 243979779 243979779 xC5PG012V.val) fun ok re3 im3 =>
    withChk 50145228 ok (extW 486 9 27 51585 [366182, 366182] [re3, im3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L3 : ckTop 50145228 xC5L3.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4 : {v : Nat // v = cstL45 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    chainC4 false 0 9 cs 27 (fldAt 0 243979779 xC5PG012V.val) (fldAt 243979779 243979779 xC5PG012V.val) fun re4 im4 wr4 wi4 =>
    recB2 50145228 162089751 (true && fitW 162089751 [wr4, wi4]) (extW 486 9 27 51585 [281933, 281933] [re4, im4]) [wr4, wi4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L4 : ckTop 374324730 xC5L4.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5 : {v : Nat // v = cstL45 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    bodyC5 false 0 9 27 cs ⟨false, true, true, false, false, true, false, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q95.wr 7) (Pilot.Q95.wr 8)
      (fldAt 50145228 162089751 xC5L4.val) (fldAt 212234979 162089751 xC5L4.val) fun ok re5 im5 =>
    natStrict (re5 &&& cs.mh7) fun r5h =>
    natStrict (im5 &&& cs.mh7) fun i5h =>
    recB2 50145228 39255192 (ok && fitW 39255192 [r5h, i5h]) (extW 486 9 27 51585 [197685, 197685] [re5, im5]) [r5h, i5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L5 : ckTop 128655612 xC5L5.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L67 : {v : Nat // v = cstL67 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    chainC67 false 0 9 cs 27 (fldAt 0 243979779 xC5PG012V.val) (fldAt 243979779 243979779 xC5PG012V.val)
      (fldAt 50145228 162089751 xC5L4.val) (fldAt 212234979 162089751 xC5L4.val) (fldAt 50145228 39255192 xC5L5.val) (fldAt 89400420 39255192 xC5L5.val) fun F =>
    withChk 100290456 true (extW 486 9 27 51585 [113435, 113435, 29187, 29187] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L67 : ckTop 100290456 xC5L67.val = true := by
  decide +kernel
end Pilot.Nd95
end
section
noncomputable section
namespace CutSound.PagesL5
open Finset CutSound.Word CutSound.PagesU1 CutSound.PagesU1b CutSound.PagesU3 CutSound.PagesU4
theorem split_sums (f : ℕ → ℕ) (c m : ℕ) :
    ∑ L ∈ range (c + m), f L = ∑ L ∈ range c, f L + ∑ L ∈ range m, f (c + L) ∧
    ∑ L ∈ range (c + m), L * f L =
      ∑ L ∈ range c, L * f L + (c * ∑ L ∈ range m, f (c + L) + ∑ L ∈ range m, L * f (c + L)) := by
  refine ⟨Finset.sum_range_add f c m, ?_⟩
  rw [Finset.sum_range_add (fun L => L * f L) c m, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun L _ => by ring)
theorem foldAdd_eq (f : ℕ → ℕ) (c m : ℕ) :
    Pilot.NodesL.foldAdd c (∑ L ∈ range c, f L, ∑ L ∈ range c, L * f L)
      (∑ L ∈ range m, f (c + L), ∑ L ∈ range m, L * f (c + L)) =
      (∑ L ∈ range (c + m), f L, ∑ L ∈ range (c + m), L * f L) := by
  obtain ⟨e0, e1⟩ := split_sums f c m
  rw [e0, e1]
  show (∑ L ∈ range c, f L + ∑ L ∈ range m, f (c + L),
      ∑ L ∈ range c, L * f L + c * ∑ L ∈ range m, f (c + L) + ∑ L ∈ range m, L * f (c + L)) = _
  rw [Nat.add_assoc]
theorem phase_bounds {c B : ℕ} {f : ℕ → ℕ} (h0 : ∑ L ∈ range c, f L < B) (h1 : ∑ L ∈ range c, L * f L < B) :
    ∀ p < 3, PS c p f < B ∧ PM c p f < B := by
  intro p hp
  have e0 := PS_sum c f
  have e1 := PM_sum c f
  interval_cases p <;> constructor <;> omega
theorem foldT_r0 {c : ℕ} {f : ℕ → ℕ} (h0 : ∑ L ∈ range c, f L < 2^128) (h1 : ∑ L ∈ range c, L * f L < 2^128) :
    Pilot.NodesL.foldT (recT0 c f) = (∑ L ∈ range c, f L, ∑ L ∈ range c, L * f L) := by
  unfold Pilot.NodesL.foldT recT0
  rw [pair_fld0 h0, pair_fld1 h0 h1]
theorem foldC_rF {c : ℕ} {f : ℕ → ℕ} (hb : PB c f) :
    Pilot.NodesL.foldC (recF c f) = (∑ L ∈ range c, f L, ∑ L ∈ range c, L * f L) := by
  unfold Pilot.NodesL.foldC
  rw [m0_recF hb, mL_recF hb]
theorem winT_rec {TW nW c M m : ℕ} {tf : ℕ → ℕ} (hTW : 0 < TW) (hf : Fits TW M tf) (hc : c + nW ≤ M)
    (hm : m ≤ nW) (h0 : ∑ L ∈ range m, tf (c + L) < 2^TW - 1) (h1 : ∑ L ∈ range m, L * tf (c + L) < 2^TW - 1)
    (h0' : ∑ L ∈ range m, tf (c + L) < 2^128) (h1' : ∑ L ∈ range m, L * tf (c + L) < 2^128) :
    Pilot.NodesL.foldWinT TW m (Pilot.NodesU.recT TW nW c (packed TW M tf)) =
      (∑ L ∈ range m, tf (c + L), ∑ L ∈ range m, L * tf (c + L)) := by
  unfold Pilot.NodesL.foldWinT
  rw [recT_cut hf hc (show 0 + m ≤ nW by omega)]
  simp only [Nat.zero_add]
  rw [foldPair_packed hTW (fun L => tf (c + L)) h0 h1]
  exact foldT_r0 h0' h1'
theorem foldPair_phase {w m p : ℕ} (hw3 : 0 < 3 * w) (g : ℕ → ℕ)
    (h0 : PS m p g < 2^(3*w) - 1) (h1 : PM m p g < 2^(3*w) - 1) :
    Pilot.NodesU.foldPair (3 * w)
        (packed (3 * w) ((m + 2) / 3) (fun t => if 3 * t + p < m then g (3 * t + p) else 0)) =
      PS m p g + (PM m p g <<< 128) := by
  unfold PS at h0 ⊢
  unfold PM at h1 ⊢
  exact foldPair_packed hw3 _ h0 h1
theorem winC_packed {w m : ℕ} {g : ℕ → ℕ} (hw : 0 < w) (hfm : Fits w m g)
    (h0 : ∀ p < 3, PS m p g < 2^(3*w) - 1) (h1 : ∀ p < 3, PM m p g < 2^(3*w) - 1) (hb : PB m g) :
    Pilot.NodesL.foldC (Pilot.NodesU.catW 256
      [Pilot.NodesU.foldPair (3 * w) (Pilot.NodesU.phase w 0 ((m + 2) / 3) (packed w m g)),
       Pilot.NodesU.foldPair (3 * w) (Pilot.NodesU.phase w 1 ((m + 2) / 3) (packed w m g)),
       Pilot.NodesU.foldPair (3 * w) (Pilot.NodesU.phase w 2 ((m + 2) / 3) (packed w m g))]) =
      (∑ L ∈ range m, g L, ∑ L ∈ range m, L * g L) := by
  have hw3 : 0 < 3 * w := by omega
  have e0 := foldPair_phase hw3 g (h0 0 (by norm_num)) (h1 0 (by norm_num))
  have e1 := foldPair_phase hw3 g (h0 1 (by norm_num)) (h1 1 (by norm_num))
  have e2 := foldPair_phase hw3 g (h0 2 (by norm_num)) (h1 2 (by norm_num))
  rw [phase_packed hw g hfm 0 ((m + 2) / 3), phase_packed hw g hfm 1 ((m + 2) / 3),
    phase_packed hw g hfm 2 ((m + 2) / 3), e0, e1, e2]
  have e := foldC_rF hb
  unfold recF at e
  exact e
set_option maxRecDepth 16384 in
theorem winC_rec {w nW c M m V : ℕ} {bf : ℕ → ℕ} (hw : 0 < w)
    (hdec : Pilot.ChainU.decodeB w M V = packed w M bf) (hf : Fits w M bf) (hc : c + nW ≤ M) (hm : m ≤ nW)
    (h0 : ∀ p < 3, PS m p (fun L => bf (c + L)) < 2^(3*w) - 1)
    (h1 : ∀ p < 3, PM m p (fun L => bf (c + L)) < 2^(3*w) - 1) (hb : PB m (fun L => bf (c + L))) :
    Pilot.NodesL.foldWinC w m (Pilot.NodesU.recC w nW c M V) =
      (∑ L ∈ range m, bf (c + L), ∑ L ∈ range m, L * bf (c + L)) := by
  have hfm : Fits w m (fun L => bf (c + L)) := fun i hi => hf (c + i) (by omega)
  unfold Pilot.NodesL.foldWinC
  simp only [ChainUW.natStrict_eq]
  rw [recC_cut hdec hf hc (show 0 + m ≤ nW by omega)]
  simp only [Nat.zero_add]
  exact winC_packed hw hfm h0 h1 hb
theorem foldAtT_eq {TW nW c M m : ℕ} {tf : ℕ → ℕ} (hTW : 0 < TW) (hTW128 : TW ≤ 128) (hf : Fits TW M tf)
    (hc : c + nW ≤ M) (hm : m ≤ nW) (h0 : ∑ L ∈ range (c + m), tf L < 2^TW - 1)
    (h1 : ∑ L ∈ range (c + m), L * tf L < 2^TW - 1) :
    Pilot.NodesL.foldAtT TW nW c m (Pilot.NodesU.recT TW nW c (packed TW M tf)) =
      (∑ L ∈ range (c + m), tf L, ∑ L ∈ range (c + m), L * tf L) := by
  obtain ⟨s0, s1⟩ := split_sums tf c m
  have hP : 2^TW - 1 < 2^128 := by
    have e1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hTW128
    have e2 := Nat.two_pow_pos TW
    omega
  have l0 : ∑ L ∈ range c, tf L < 2^TW - 1 := by omega
  have l1 : ∑ L ∈ range c, L * tf L < 2^TW - 1 := by omega
  have w0 : ∑ L ∈ range m, tf (c + L) < 2^TW - 1 := by omega
  have w1 : ∑ L ∈ range m, L * tf (c + L) < 2^TW - 1 := by omega
  have lo : Pilot.NodesL.foldT (Pilot.NodesU.recT TW nW c (packed TW M tf) >>> (TW * nW)) =
      (∑ L ∈ range c, tf L, ∑ L ∈ range c, L * tf L) := by
    rw [recT_low hTW hf (by omega) l0 l1]
    exact foldT_r0 (lt_trans l0 hP) (lt_trans l1 hP)
  unfold Pilot.NodesL.foldAtT
  rw [ChainUW.natStrict_eq, lo, winT_rec hTW hf hc hm w0 w1 (lt_trans w0 hP) (lt_trans w1 hP)]
  exact foldAdd_eq tf c m
theorem foldAtC_eq {w nW c M m V : ℕ} {bf : ℕ → ℕ} (hw : 0 < w) (hw3 : 3 * w ≤ 128)
    (hdec : Pilot.ChainU.decodeB w M V = packed w M bf) (hf : Fits w M bf) (hc : c + nW ≤ M) (hm : m ≤ nW)
    (h0 : ∑ L ∈ range (c + m), bf L < 2^(3*w) - 1) (h1 : ∑ L ∈ range (c + m), L * bf L < 2^(3*w) - 1) :
    Pilot.NodesL.foldAtC w nW c m (Pilot.NodesU.recC w nW c M V) =
      (∑ L ∈ range (c + m), bf L, ∑ L ∈ range (c + m), L * bf L) := by
  obtain ⟨s0, s1⟩ := split_sums bf c m
  have hP : 2^(3*w) - 1 < 2^128 := by
    have e1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hw3
    have e2 := Nat.two_pow_pos (3*w)
    omega
  have l0 : ∑ L ∈ range c, bf L < 2^(3*w) - 1 := by omega
  have l1 : ∑ L ∈ range c, L * bf L < 2^(3*w) - 1 := by omega
  have w0 : ∑ L ∈ range m, bf (c + L) < 2^(3*w) - 1 := by omega
  have w1 : ∑ L ∈ range m, L * bf (c + L) < 2^(3*w) - 1 := by omega
  have pl := phase_bounds l0 l1
  have pw := phase_bounds w0 w1
  have bl : PB c bf := fun p hp => ⟨lt_trans (pl p hp).1 hP, lt_trans (pl p hp).2 hP⟩
  have bw : PB m (fun L => bf (c + L)) := fun p hp => ⟨lt_trans (pw p hp).1 hP, lt_trans (pw p hp).2 hP⟩
  have lo : Pilot.NodesL.foldC (Pilot.NodesU.recC w nW c M V >>> (w * nW)) =
      (∑ L ∈ range c, bf L, ∑ L ∈ range c, L * bf L) := by
    rw [recC_low hw hdec hf (by omega) (fun p hp => (pl p hp).1) (fun p hp => (pl p hp).2)]
    exact foldC_rF bl
  unfold Pilot.NodesL.foldAtC
  rw [ChainUW.natStrict_eq, lo,
    winC_rec hw hdec hf hc hm (fun p hp => (pw p hp).1) (fun p hp => (pw p hp).2) bw]
  exact foldAdd_eq bf c m
theorem stFieldS_eq {c bs beta : ℕ} {tf zf a1f b1f a2f b2f : ℕ → ℕ} {G : ℕ → ℕ → ℕ} {s : ℕ} (hs : s < 6)
    (hrc : ∀ L < c, Pilot.ChainU.recon6 beta (tf L) (zf L) (a1f L) (b1f L) (a2f L) (b2f L) =
      ([G 0 L, G 1 L, G 2 L, G 3 L, G 4 L, G 5 L], true)) :
    Pilot.NodesL.stFieldS c bs beta (∑ L ∈ range c, tf L, ∑ L ∈ range c, L * tf L)
      (∑ L ∈ range c, zf L, ∑ L ∈ range c, L * zf L) (∑ L ∈ range c, a1f L, ∑ L ∈ range c, L * a1f L)
      (∑ L ∈ range c, b1f L, ∑ L ∈ range c, L * b1f L) (∑ L ∈ range c, a2f L, ∑ L ∈ range c, L * a2f L)
      (∑ L ∈ range c, b2f L, ∑ L ∈ range c, L * b2f L) s =
      ∑ L ∈ range c, 6 * G s L +
        ((bs * ∑ L ∈ range c, 6 * G s L + ∑ L ∈ range c, L * (6 * G s L)) <<< 128) := by
  have lane : ∀ L ∈ range c, tf L + Pilot.NodesU.rowP s (zf L) (a1f L) (b1f L) (a2f L) (b2f L) beta =
      Pilot.NodesU.rowN s (zf L) (a1f L) (b1f L) (a2f L) (b2f L) beta + 6 * G s L :=
    fun L hL => rowPN_lane (fun q => G q L) (hrc L (Finset.mem_range.mp hL)) hs
  have hsum := Finset.sum_congr rfl lane
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    rowP_sum (range c) zf a1f b1f a2f b2f (fun _ => beta) hs,
    rowN_sum (range c) zf a1f b1f a2f b2f (fun _ => beta) hs] at hsum
  have hbc : ∑ L ∈ range c, beta = beta * c := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm c beta]
  rw [hbc] at hsum
  have laneM : ∀ L ∈ range c, L * tf L + Pilot.NodesU.rowP s (L * zf L) (L * a1f L) (L * b1f L) (L * a2f L)
      (L * b2f L) (L * beta) =
      Pilot.NodesU.rowN s (L * zf L) (L * a1f L) (L * b1f L) (L * a2f L) (L * b2f L) (L * beta) +
        L * (6 * G s L) := by
    intro L hL
    have h := congrArg (fun x => L * x) (lane L hL)
    simp only [Nat.mul_add, rowP_mul L _ _ _ _ _ _ hs, rowN_mul L _ _ _ _ _ _ hs] at h
    exact h
  have hsumM := Finset.sum_congr rfl laneM
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    rowP_sum (range c) (fun L => L * zf L) (fun L => L * a1f L) (fun L => L * b1f L) (fun L => L * a2f L)
      (fun L => L * b2f L) (fun L => L * beta) hs,
    rowN_sum (range c) (fun L => L * zf L) (fun L => L * a1f L) (fun L => L * b1f L) (fun L => L * a2f L)
      (fun L => L * b2f L) (fun L => L * beta) hs] at hsumM
  have hbm : ∑ L ∈ range c, L * beta = beta * (c * (c - 1) / 2) := by
    rw [← Finset.sum_mul, Finset.sum_range_id, Nat.mul_comm (c * (c - 1) / 2) beta]
  rw [hbm] at hsumM
  have hA : ∑ L ∈ range c, tf L +
      Pilot.NodesU.rowP s (∑ L ∈ range c, zf L) (∑ L ∈ range c, a1f L) (∑ L ∈ range c, b1f L)
        (∑ L ∈ range c, a2f L) (∑ L ∈ range c, b2f L) (beta * c) -
      Pilot.NodesU.rowN s (∑ L ∈ range c, zf L) (∑ L ∈ range c, a1f L) (∑ L ∈ range c, b1f L)
        (∑ L ∈ range c, a2f L) (∑ L ∈ range c, b2f L) (beta * c) = ∑ L ∈ range c, 6 * G s L := by
    omega
  have hB : ∑ L ∈ range c, L * tf L +
      Pilot.NodesU.rowP s (∑ L ∈ range c, L * zf L) (∑ L ∈ range c, L * a1f L) (∑ L ∈ range c, L * b1f L)
        (∑ L ∈ range c, L * a2f L) (∑ L ∈ range c, L * b2f L) (beta * (c * (c - 1) / 2)) -
      Pilot.NodesU.rowN s (∑ L ∈ range c, L * zf L) (∑ L ∈ range c, L * a1f L) (∑ L ∈ range c, L * b1f L)
        (∑ L ∈ range c, L * a2f L) (∑ L ∈ range c, L * b2f L) (beta * (c * (c - 1) / 2)) =
      ∑ L ∈ range c, L * (6 * G s L) := by
    omega
  unfold Pilot.NodesL.stFieldS
  simp only [ChainUW.natStrict_eq]
  rw [hA, hB]
end CutSound.PagesL5
end
end
section
noncomputable section
namespace CutSound.PagesSub
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord CutSound.PagesShort
  CutSound.PagesL1
theorem subC_eq (S nc v : ℕ) : Pilot.NodesPK.subC S nc v = packed S nc (fun _ => v) := by
  unfold Pilot.NodesPK.subC
  rw [natSum_eq]
  simp only [packed, word, Nat.shiftLeft_eq, pow_mul]
theorem sub_biased {S nc : ℕ} (u : ℕ → ℤ) (hu : ∀ c < nc, -(2:ℤ)^(S-1) ≤ u c ∧ u c < 2^(S-1)) :
    (∑ c ∈ range nc, u c * 2^(S*c)) + ((packed S nc (fun _ => 2^(S-1)) : ℕ) : ℤ) =
      ((packed S nc (fun c => (u c + 2^(S-1)).toNat) : ℕ) : ℤ) := by
  simp only [packed, word]
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  have h := hu c (Finset.mem_range.mp hc)
  rw [Int.toNat_of_nonneg (show (0:ℤ) ≤ u c + 2^(S-1) by linarith [h.1]), pow_mul]
  ring
theorem sub_fits {S nc : ℕ} (hS : 0 < S) (u : ℕ → ℤ) (hu : ∀ c < nc, -(2:ℤ)^(S-1) ≤ u c ∧ u c < 2^(S-1)) :
    Fits S nc (fun c => (u c + 2^(S-1)).toNat) := by
  intro c hc
  have hb := hu c hc
  have hs := two_pow_split hS
  have e : (((u c + 2^(S-1)).toNat : ℕ) : ℤ) = u c + 2^(S-1) :=
    Int.toNat_of_nonneg (by linarith [hb.1])
  have h3 : (((u c + 2^(S-1)).toNat : ℕ) : ℤ) < ((2^S : ℕ) : ℤ) := by
    rw [e]
    push_cast
    linarith [hb.2]
  show (u c + 2^(S-1)).toNat < 2^S
  exact_mod_cast h3
theorem subNonneg_spec {L S nc m x : ℕ} {u : ℕ → ℕ → ℤ} (hS : 0 < S) (hL : S * nc ≤ L)
    (hr : Rep L m x (fun j => ∑ c ∈ range nc, u c j * 2^(S*c)))
    (hu : ∀ j < m, ∀ c < nc, -(2:ℤ)^(S-1) ≤ u c j ∧ u c j < 2^(S-1))
    (h : Pilot.NodesPK.subNonneg L S nc m x = true) :
    ∀ j < m, ∀ c < nc, 0 ≤ u c j := by
  intro j hj c hc
  have hL0 : 0 < L := lt_of_lt_of_le (Nat.mul_pos hS (by omega)) hL
  have hSL : 2^(S*nc) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) hL
  unfold Pilot.NodesPK.subNonneg at h
  simp only [ChainUW.natStrict_eq, beq_iff_eq] at h
  have hH : Pilot.ones L m * Pilot.NodesPK.subC S nc (1 <<< (S - 1)) =
      packed L m (fun _ => packed S nc (fun _ => 2^(S-1))) := by
    rw [subC_eq, Nat.one_shiftLeft, pones]
    exact constant_eq L m _ hL0
  rw [hH] at h
  have hbS : Fits S nc (fun _ => 2^(S-1)) := fun _ _ => CutSound.PagesU1.half_lt hS
  have hdig : ∀ i < m, Fits S nc (fun c => (u c i + 2^(S-1)).toNat) :=
    fun i hi => sub_fits hS (fun c => u c i) (hu i hi)
  have hval : ∀ i < m, (∑ c ∈ range nc, u c i * 2^(S*c)) + ((packed S nc (fun _ => 2^(S-1)) : ℕ) : ℤ) =
      ((packed S nc (fun c => (u c i + 2^(S-1)).toNat) : ℕ) : ℤ) :=
    fun i hi => sub_biased (fun c => u c i) (hu i hi)
  have hv : ∀ i < m, 0 ≤ (∑ c ∈ range nc, u c i * 2^(S*c)) + ((packed S nc (fun _ => 2^(S-1)) : ℕ) : ℤ) ∧
      (∑ c ∈ range nc, u c i * 2^(S*c)) + ((packed S nc (fun _ => 2^(S-1)) : ℕ) : ℤ) < 2^L := by
    intro i hi
    rw [hval i hi]
    constructor
    · exact_mod_cast Nat.zero_le _
    · have h1 := packed_lt S nc _ (hdig i hi)
      exact_mod_cast lt_of_lt_of_le h1 hSL
  have hr2 : Rep L m ((x &&& Pilot.lowMask (L*m)) + packed L m (fun _ => packed S nc (fun _ => 2^(S-1))))
      (fun i => (∑ c ∈ range nc, u c i * 2^(S*c)) + ((packed S nc (fun _ => 2^(S-1)) : ℕ) : ℤ)) := by
    apply rep_congr (rep_add (rep_lm hr) (rep_packed L m (fun _ => packed S nc (fun _ => 2^(S-1)))))
    intro i _
    rfl
  rw [decode_nat L m _ _ hv hr2] at h
  have hd : ∀ i < m, ((∑ c ∈ range nc, u c i * 2^(S*c)) + ((packed S nc (fun _ => 2^(S-1)) : ℕ) : ℤ)).toNat =
      packed S nc (fun c => (u c i + 2^(S-1)).toNat) := by
    intro i hi
    rw [hval i hi]
    simp
  rw [pack_congr L m hd] at h
  have hF : Fits L m (fun i => packed S nc (fun c => (u c i + 2^(S-1)).toNat)) :=
    fun i hi => lt_of_lt_of_le (packed_lt S nc _ (hdig i hi)) hSL
  have hB : Fits L m (fun _ => packed S nc (fun _ => 2^(S-1))) :=
    fun _ _ => lt_of_lt_of_le (packed_lt S nc _ hbS) hSL
  rw [word_and hL0 _ _ hF hB] at h
  have hF2 : Fits L m (fun i => packed S nc (fun c => (u c i + 2^(S-1)).toNat) &&& packed S nc (fun _ => 2^(S-1))) :=
    fun i hi => lt_of_le_of_lt Nat.and_le_right (hB i hi)
  have e1 := laneE_word L m _ hF2 hj
  have e2 := laneE_word L m (fun _ => packed S nc (fun _ => 2^(S-1))) hB hj
  have h' : packed L m (fun i => packed S nc (fun c => (u c i + 2^(S-1)).toNat) &&& packed S nc (fun _ => 2^(S-1))) =
      packed L m (fun _ => packed S nc (fun _ => 2^(S-1))) := h
  rw [h', e2] at e1
  beta_reduce at e1
  rw [word_and hS _ _ (hdig j hj) hbS] at e1
  have e1' : packed S nc (fun _ => 2^(S-1)) = packed S nc (fun c => (u c j + 2^(S-1)).toNat &&& 2^(S-1)) := e1
  have hG2 : Fits S nc (fun c => (u c j + 2^(S-1)).toNat &&& 2^(S-1)) :=
    fun _ _ => lt_of_le_of_lt Nat.and_le_right (CutSound.PagesU1.half_lt hS)
  have f1 := laneE_word S nc _ hG2 hc
  have f2 := laneE_word S nc (fun _ => 2^(S-1)) hbS hc
  rw [← e1', f2] at f1
  beta_reduce at f1
  have e4 : ((u c j + 2^(S-1)).toNat).testBit (S-1) = true := by
    have h6 := congrArg (fun z => Nat.testBit z (S-1)) f1
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at h6
    first | exact h6.symm | exact h6
  have e5 : 2^(S-1) ≤ (u c j + 2^(S-1)).toNat := Nat.ge_two_pow_of_testBit e4
  have hu' := hu j hj c hc
  have e6 : (((u c j + 2^(S-1)).toNat : ℕ) : ℤ) = u c j + 2^(S-1) := Int.toNat_of_nonneg (by linarith [hu'.1])
  have e7 : ((2^(S-1) : ℕ) : ℤ) ≤ (((u c j + 2^(S-1)).toNat : ℕ) : ℤ) := by exact_mod_cast e5
  rw [e6] at e7
  push_cast at e7
  linarith
end CutSound.PagesSub
end
end
section
namespace Pilot.Nd95
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGra : {v : Nat // v = Pilot.NodesPK.reGs 540 486 9 30 51585 16 2 (fldAt 0 55716408 xGa.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrb : {v : Nat // v = Pilot.NodesPK.reGs 540 486 9 30 51585 16 4 xGb.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1av : {v : Nat // v = fldAt 0 50145228 xR1a.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2av : {v : Nat // v = fldAt 0 50145228 xR2a.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3av : {v : Nat // v = fldAt 0 50145228 xR3a.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4v : {v : Nat // v = fldAt 0 50145228 xC4L4.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5v : {v : Nat // v = fldAt 0 50145228 xC4L5.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4v : {v : Nat // v = fldAt 0 50145228 xC5L4.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5v : {v : Nat // v = fldAt 0 50145228 xC5L5.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1a : {v : Nat // v = Pilot.NodesU.catW 2304
      [Pilot.NodesPK.rec1 540 9 30 379952 0 true (Pilot.Q95.wr 1).A,
       Pilot.NodesPK.rec1 486 9 27 379952 1 false (Pilot.Q95.wr 7).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1b : {v : Nat // v = Pilot.NodesU.catW 2304
      [Pilot.NodesPK.rec1 486 9 27 379952 1 true (Pilot.Q95.wr 8).A,
       Pilot.NodesPK.rec1 486 9 27 379952 1 false (Pilot.Q95.wr 4).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1c : {v : Nat // v = Pilot.NodesU.catW 2304
      [Pilot.NodesPK.rec1 486 9 27 379952 1 true (Pilot.Q95.wr 5).A,
       Pilot.NodesPK.rec1 486 9 27 379952 1 true (Pilot.Q95.wr 6).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1d : {v : Nat // v = Pilot.NodesU.catW 2304
      [Pilot.NodesPK.rec1 486 9 27 379952 1 true (Pilot.Q95.wr 2).A,
       Pilot.NodesPK.rec1 486 9 27 379952 1 false (Pilot.Q95.wr 3).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def XsP : List Nat := [xGra.val, xGrb.val, xR1av.val, xR1b.val, xR2av.val, xR2b.val, xR3av.val, xR3b.val, xC4L2x.val, xC4L3.val, xC4L4v.val, xC4L5v.val, xC4L67.val, xC5L2x.val, xC5L3.val, xC5L4v.val, xC5L5v.val, xC5L67.val]
noncomputable def R1P : List Nat := [x1a.val, x1b.val, x1c.val, x1d.val]
def pP : Pilot.NodesPK.PlanP :=
  { L := 486, S := 96, hs := 9, h := 14, nW := 51585, E1 := 25072614, beta := 67108864, n1 := 379952,
    a0 := 84250, Wb0 := 618930,
    bs := [168499, 252748, 336997, 421245, 505495, 589743],
    cs := [450431, 366182, 281933, 197685, 113435, 29187],
    lay := [(0, 30), (243, 27), (243, 27), (243, 27), (243, 27), (243, 27), (243, 27), (243, 27)],
    src := [[(0, 0), (13, 0), (13, 1), (6, 0), (8, 0), (8, 1), (2, 0), (4, 0)], [(0, 1), (14, 0), (14, 1), (6, 1), (9, 0), (9, 1), (2, 1), (4, 1)], [(1, 0), (15, 0), (15, 1), (7, 0), (10, 0), (10, 1), (3, 0), (5, 0)], [(1, 1), (16, 0), (16, 1), (7, 1), (11, 0), (11, 1), (3, 1), (5, 1)], [(1, 2), (17, 0), (17, 1), (7, 2), (12, 0), (12, 1), (3, 2), (5, 2)], [(1, 3), (17, 2), (17, 3), (7, 3), (12, 2), (12, 3), (3, 3), (5, 3)]],
    src1 := [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)] }
end Pilot.Nd95
end
section
noncomputable section
namespace CutSound.ThrMu
open CutSound.LogShort
open scoped ArithmeticFunction.Moebius
def moeb (d : ℕ) : ℤ := if d.Coprime wheel then μ d else 0
theorem spf_zero (d k : ℕ) : Pilot.Thr.spf d 0 k = 0 := rfl
theorem spf_succ (d fuel k : ℕ) :
    Pilot.Thr.spf d (fuel + 1) k = if Nat.mod d k = 0 then k else Pilot.Thr.spf d fuel (k + 1) := rfl
theorem spf_spec (d : ℕ) : ∀ (fuel k : ℕ),
    (Pilot.Thr.spf d fuel k = 0 ∧ ∀ j, k ≤ j → j < k + fuel → ¬ j ∣ d) ∨
    (k ≤ Pilot.Thr.spf d fuel k ∧ Pilot.Thr.spf d fuel k < k + fuel ∧ Pilot.Thr.spf d fuel k ∣ d ∧
      ∀ j, k ≤ j → j < Pilot.Thr.spf d fuel k → ¬ j ∣ d)
  | 0, k => Or.inl ⟨spf_zero d k, fun j h1 h2 => absurd h2 (by omega)⟩
  | fuel + 1, k => by
    rw [spf_succ]
    by_cases hk : Nat.mod d k = 0
    · rw [if_pos hk]
      right
      exact ⟨le_refl k, by omega, Nat.dvd_of_mod_eq_zero hk, fun j h1 h2 => absurd h2 (by omega)⟩
    · rw [if_neg hk]
      have hnd : ¬ k ∣ d := fun h => hk (Nat.mod_eq_zero_of_dvd h)
      rcases spf_spec d fuel (k + 1) with ⟨h0, h1⟩ | ⟨h0, h1, h2, h3⟩
      · left
        refine ⟨h0, fun j hj1 hj2 => ?_⟩
        by_cases hjk : j = k
        · rw [hjk]
          exact hnd
        · exact h1 j (by omega) (by omega)
      · right
        refine ⟨by omega, by omega, h2, fun j hj1 hj2 => ?_⟩
        by_cases hjk : j = k
        · rw [hjk]
          exact hnd
        · exact h3 j (by omega) hj2
theorem small_gcd : ∀ k < 43, 2 ≤ k → Nat.gcd k wheel ≠ 1 := by decide +kernel
theorem coprime_ge {d k : ℕ} (hd : d.Coprime wheel) (hk : k ∣ d) (h2 : 2 ≤ k) : 43 ≤ k := by
  by_contra h
  have hc : k.Coprime wheel := Nat.Coprime.coprime_dvd_left hk hd
  exact small_gcd k (by omega) h2 hc
theorem muW_eq (d : ℕ) : Pilot.Thr.muW wheel d =
    if Nat.gcd d wheel = 1 then
      (if d = 1 then 1 else if Pilot.Thr.spf d 64 43 = 0 then -1 else if Pilot.Thr.spf d 64 43 = d then -1
        else if d = Pilot.Thr.spf d 64 43 * Pilot.Thr.spf d 64 43 then 0 else 1)
    else 0 := rfl
theorem muW_moeb {d : ℕ} (h0 : 0 < d) (h1 : d < 11449) : Pilot.Thr.muW wheel d = moeb d := by
  rw [muW_eq]
  unfold moeb
  by_cases hc : Nat.gcd d wheel = 1
  swap
  · rw [if_neg hc, if_neg (show ¬ d.Coprime wheel from hc)]
  have hc' : d.Coprime wheel := hc
  rw [if_pos hc, if_pos hc']
  by_cases hd1 : d = 1
  · rw [if_pos hd1, hd1, ArithmeticFunction.moebius_apply_one]
  rw [if_neg hd1]
  have hmf : 43 ≤ d.minFac := coprime_ge hc' (Nat.minFac_dvd d) (Nat.minFac_prime hd1).two_le
  rcases spf_spec d 64 43 with ⟨hz, hno⟩ | ⟨hlo, hhi, hdv, hmin⟩
  · rw [if_pos hz]
    have hp : d.Prime := by
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self h0 hnp
      have hlt : d.minFac < 107 := by
        by_contra hcon
        have h107 : 107 ^ 2 ≤ d.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have e107 : (107 : ℕ) ^ 2 = 11449 := by norm_num
        omega
      exact hno d.minFac hmf (by omega) (Nat.minFac_dvd d)
    rw [ArithmeticFunction.moebius_apply_prime hp]
  · have hpz : Pilot.Thr.spf d 64 43 ≠ 0 := by omega
    rw [if_neg hpz]
    have hpm : Pilot.Thr.spf d 64 43 = d.minFac := by
      apply le_antisymm
      · by_contra hlt
        exact hmin d.minFac hmf (by omega) (Nat.minFac_dvd d)
      · exact Nat.minFac_le_of_dvd (by omega) hdv
    have hpp : (Pilot.Thr.spf d 64 43).Prime := by
      rw [hpm]
      exact Nat.minFac_prime hd1
    by_cases hpd : Pilot.Thr.spf d 64 43 = d
    · rw [if_pos hpd]
      have hdp : d.Prime := by
        rw [← hpd]
        exact hpp
      rw [ArithmeticFunction.moebius_apply_prime hdp]
    rw [if_neg hpd]
    generalize hP : Pilot.Thr.spf d 64 43 = p at hpp hpd hlo hdv hpz ⊢
    obtain ⟨e, he⟩ := hdv
    by_cases hdd : d = p * p
    · rw [if_pos hdd]
      have hns : ¬ Squarefree (p * p) := fun hs => hpp.one_lt.ne' (Nat.isUnit_iff.mp (hs p (dvd_refl _)))
      rw [hdd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
    rw [if_neg hdd]
    have he1 : e ≠ 1 := by
      intro h
      apply hpd
      rw [he, h, mul_one]
    have hep : e ≠ p := by
      intro h
      apply hdd
      rw [he, h]
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · rw [h, mul_zero] at he
        omega
      · exact h
    have hedvd : e ∣ d := ⟨p, by rw [he, mul_comm]⟩
    have hemf : 43 ≤ e.minFac :=
      coprime_ge hc' ((Nat.minFac_dvd e).trans hedvd) (Nat.minFac_prime he1).two_le
    have hel : e < 267 := by
      have h3 : 43 * e ≤ p * e := Nat.mul_le_mul_right e hlo
      rw [← he] at h3
      omega
    have heprime : e.Prime := by
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self he0 hnp
      have h43 : 43 ^ 2 ≤ e.minFac ^ 2 := Nat.pow_le_pow_left hemf 2
      have e43 : (43 : ℕ) ^ 2 = 1849 := by norm_num
      omega
    have hcop : p.Coprime e := (Nat.coprime_primes hpp heprime).mpr (Ne.symm hep)
    rw [he, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hpp, ArithmeticFunction.moebius_apply_prime heprime]
    norm_num
end CutSound.ThrMu
end
end
section
namespace Pilot.Nd55
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5PF012 : {v : Nat // v = cstL2 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyPF false 0 5 27 cs ⟨false, false, true, true, true, false, false, false, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 7) (Pilot.Q55.wr 8) fun ok a1 a2 a3 =>
    recB2 0 253539180 (ok && fitW 253539180 [a1, a2, a3]) 0 [a1, a2, a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5PF012 : ckTop 760617540 xC5PF012.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5PG012V : {v : Nat // v = cstL2 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyPG false 0 5 27 cs ⟨false, false, true, true, true, false, false, false, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 7) (Pilot.Q55.wr 8) fun ok a1 a2 a3 =>
    combV false cs (xsgOf false 0 ⟨false, false, true, true, true, false, false, false, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩)
      (fldAt 0 253539180 xC5PF012.val) (fldAt 253539180 253539180 xC5PF012.val) (fldAt 507078360 253539180 xC5PF012.val) a1 a2 a3 fun vr2 vi2 =>
    recB2 0 253539183 (ok && fitW 253539183 [vr2, vi2]) 0 [vr2, vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5PG012V : ckTop 507078366 xC5PG012V.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L2x : {v : Nat // v = cstL2 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    withChk 52105000 true (extW 270 5 27 96486 [842548, 842548] (bias2 cs [(fldAt 0 253539183 xC5PG012V.val), (fldAt 253539183 253539183 xC5PG012V.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L2x : ckTop 52105000 xC5L2x.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L3r : {v : Nat // v = cstL3c 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyC3c false false 0 5 27 cs ⟨false, false, true, true, true, false, false, false, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 7) (Pilot.Q55.wr 8)
      (fldAt 0 253539183 xC5PG012V.val) (fldAt 253539183 253539183 xC5PG012V.val) fun ok v =>
    withChk 26052500 ok (extW 270 5 27 96486 [684955] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L3r : ckTop 26052500 xC5L3r.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L3i : {v : Nat // v = cstL3c 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyC3c true false 0 5 27 cs ⟨false, false, true, true, true, false, false, false, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 7) (Pilot.Q55.wr 8)
      (fldAt 0 253539183 xC5PG012V.val) (fldAt 253539183 253539183 xC5PG012V.val) fun ok v =>
    withChk 26052500 ok (extW 270 5 27 96486 [684955] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L3i : ckTop 26052500 xC5L3i.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4r : {v : Nat // v = cstL45 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    chainC4c false false 0 5 cs 27 (fldAt 0 253539183 xC5PG012V.val) (fldAt 253539183 253539183 xC5PG012V.val) fun v =>
    recB2 26052500 168438963 (true && fitW 168438963 [v]) (extW 270 5 27 96486 [527362] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L4r : ckTop 194491463 xC5L4r.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4i : {v : Nat // v = cstL45 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    chainC4c true false 0 5 cs 27 (fldAt 0 253539183 xC5PG012V.val) (fldAt 253539183 253539183 xC5PG012V.val) fun v =>
    recB2 26052500 168438963 (true && fitW 168438963 [v]) (extW 270 5 27 96486 [527362] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L4i : ckTop 194491463 xC5L4i.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5r : {v : Nat // v = cstL45 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyC5c false false 0 5 27 cs ⟨false, false, true, true, true, false, false, false, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 7) (Pilot.Q55.wr 8)
      (fldAt 26052500 168438963 xC5L4r.val) (fldAt 26052500 168438963 xC5L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 26052500 40788900 (ok && fitW 40788900 [vh]) (extW 270 5 27 96486 [369770] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L5r : ckTop 66841400 xC5L5r.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5i : {v : Nat // v = cstL45 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyC5c true false 0 5 27 cs ⟨false, false, true, true, true, false, false, false, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 7) (Pilot.Q55.wr 8)
      (fldAt 26052500 168438963 xC5L4r.val) (fldAt 26052500 168438963 xC5L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 26052500 40788900 (ok && fitW 40788900 [vh]) (extW 270 5 27 96486 [369770] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L5i : ckTop 66841400 xC5L5i.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L67 : {v : Nat // v = cstL47 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    chainC6 false 0 5 cs 27 (fldAt 0 253539183 xC5PG012V.val) (fldAt 253539183 253539183 xC5PG012V.val) (fldAt 26052500 168438963 xC5L4r.val) (fldAt 26052500 168438963 xC5L4i.val) fun re6 im6 =>
    chainC7 false 0 5 cs 27 (fldAt 0 253539183 xC5PG012V.val) (fldAt 253539183 253539183 xC5PG012V.val) (fldAt 26052500 40788900 xC5L5r.val) (fldAt 26052500 40788900 xC5L5i.val) fun re7 im7 =>
    withChk 104210000 true (extW 270 5 27 96486 [212176, 212176, 54584, 54584] [re6, im6, re7, im7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L67 : ckTop 104210000 xC5L67.val = true := by
  decide +kernel
end Pilot.Nd55
end
section
noncomputable section
namespace CutSound.S1G63
open CutSound.S1Gen CutSound.SegQ CutSound.SegPSem
def segs : List (Pilot.SegBox Pilot.Q63.sg) := Pilot.S63.s21
theorem ok : segs.all (fun x => Pilot.Q63.okS x.1 x.2.2.2.2.val) = true := by
  unfold segs
  exact Pilot.S63.ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hl : Pilot.WordsP.hsOf Pilot.Q63.rs = segs.map (fun x => x.1) := by decide +kernel
theorem lval : Pilot.S63.l21 = segs.map (fun x => x.2.2.2.2.val) := by
  unfold Pilot.S63.l21 segs
  rfl
theorem flags : ∀ x ∈ segs, Pilot.Q63.okS x.1 (@sgOf Pilot.Q63.sg x) = true :=
  segbox_flags (sg := Pilot.Q63.sg) (okS := Pilot.Q63.okS) segs ok
theorem cover : Edge.Covers 139950 1 (Edge.unit Pilot.Q63.seed) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 139950 by norm_num) 12
  have hi := Real.exp_bound' (n:=12) (show (0 : ℝ) ≤ 1 / 139950 by norm_num)
    (show (1 : ℝ) / 139950 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (Pilot.Q63.seed : ℝ) ≤ (Edge.scale : ℝ) * Real.exp (1 / 139950) ∧
    (Edge.scale : ℝ) * Real.exp (1 / 139950) ≤ ((Pilot.Q63.seed + 1 : ℕ) : ℝ)
  norm_num only [Pilot.Q63.seed, Edge.scale_val, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]
theorem hodd : 63 / 2 * 2 + 1 = 63 := by norm_num
theorem hq3 : 3 ≤ 63 := by norm_num
theorem hcap : 1000000001 < 2^32 := by norm_num
set_option maxRecDepth 65536 in
def hqL : (Hist.phasePrimes 63).length ≤ 11 := by decide +kernel
theorem hrange : ∀ h ∈ [14, 13, 12, 11, 8, 6, 3], 3 ≤ h ∧ h ≤ 17 := by decide
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mhi : ∀ h ∈ [14, 13, 12, 11, 8, 6, 3], (HEdge.mhi Pilot.Q63.seed h).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q63.seed h).2 ≤ 2^161 := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hel : segs.all (fun x => decide (x.2.2.2.1 < 2^40) && decide (x.1 ∈ [14, 13, 12, 11, 8, 6, 3])) = true := by
  decide +kernel
theorem elem {x : Pilot.SegBox Pilot.Q63.sg} (hx : x ∈ segs) :
    x.2.2.2.1 < 2^40 ∧ (HEdge.mhi Pilot.Q63.seed x.1).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q63.seed x.1).2 ≤ 2^161 ∧
      3 ≤ x.1 ∧ x.1 ≤ 17 := by
  have h1 := List.all_eq_true.mp hel x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, (mhi x.1 h1.2).1, (mhi x.1 h1.2).2, (hrange x.1 h1.2).1, (hrange x.1 h1.2).2⟩
set_option maxRecDepth 65536 in
def uOk : uOkQ 63 29 9 26 Pilot.Q63.us = true := by decide +kernel
set_option maxRecDepth 65536 in
def t16 : Pilot.Q63.us.length * 127 < 2^16 := by decide +kernel
theorem okU {x : Pilot.SegBox Pilot.Q63.sg} (hx : x ∈ segs) :
    Pilot.SegP.okSegP 26 1044 x.1 (Pilot.SegP.segRecU 63 Pilot.Q63.seed 1000000001 175459 26 29 9 Pilot.Q63.us x.1 x.2.1 x.2.2.1 x.2.2.2.1) = true := by
  have h := flags x hx
  unfold Pilot.Q63.okS sgOf Pilot.Q63.sg at h
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [CutSound.SegQB.segRecUB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap uOk t16] at h
  exact h
theorem cls {x : Pilot.SegBox Pilot.Q63.sg} (hx : x ∈ segs) {c : ℕ} (hc : c < Pilot.Q63.us.length) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * (29 * c))) &&& Pilot.lowMask (Pilot.SegP.nl x.1 * 29) =
      triW x.1 29 9 (Nat.mod (x.2.2.2.1 - 3 * 175459) 3) (bcnt 63 139950 1000000001 x.1 x.2.2.2.1) (Pilot.Q63.us.getD c 0) := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q63.sg
  rw [CutSound.SegQB.segRecUB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap uOk t16]
  exact SegPBatch.batchU_class cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap uOk (okU hx) hc
theorem tslice {x : Pilot.SegBox Pilot.Q63.sg} (hx : x ∈ segs) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * (29 * Pilot.Q63.us.length))) &&&
        Pilot.lowMask ((1 <<< x.1) * 26) = tslW x.1 26 Pilot.Q63.us (bcnt 63 139950 1000000001 x.1 x.2.2.2.1) := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q63.sg
  rw [CutSound.SegQB.segRecUB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap uOk t16]
  exact SegPBatch.batchU_T cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap uOk (okU hx)
end CutSound.S1G63
end
end
