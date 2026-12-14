import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleActualBudgets
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleRowNumeric
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleBlockCertificate

namespace RectangleFullLocal
open Finset
open RectangleActualRows (keys weight S gaps)
open RectangleActualIncidence (Geometry)
open RectangleFrozenAssembly (ints)
open RectangleFrozenTransport (intProd)
open scoped Classical

def scale (M j : ℕ) : ℝ := (M:ℝ)^2*max (M:ℝ) ((2:ℝ)^j)

def logSize (K M : ℕ) : ℝ := ((Nat.log 2 (M+K)+1:ℕ):ℝ)

theorem weight_cube {K M j : ℕ} {A B : Finset ℕ} (g : Geometry K M A B)
    (hPA : RectangleControlBlocks.Profile K M j (ints A)) :
    (∑ z∈keys A B,(weight A z)^3) ≤ 8*max M ((2:ℕ)^j)*M^3 := by
  have hk : 0 < K := by have := g.hK; omega
  let U := 8*max M ((2:ℕ)^j)
  have h := RectangleRowInputs.additive_budget (ints A) hk
    ((RectangleFrozenAssembly.ints_card A).le.trans g.hA) g.wA hPA (ints A) (gaps A)
  have h' : (∑ h∈gaps A, (RectangleEnergyUnion.count (ints A) (ints A) h)^3) ≤ U*M^2 :=
    h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      ((RectangleFrozenAssembly.ints_card A).le.trans g.hA) 2))
  unfold keys
  rw [Finset.sum_product B (gaps A) (fun z => (weight A z)^3)]
  calc
    _ ≤ ∑ _p∈B,U*M^2 := Finset.sum_le_sum fun p _ => h'
    _ = B.card*(U*M^2) := by simp
    _ ≤ M*(U*M^2) := Nat.mul_le_mul_right _ g.hB
    _ = _ := by dsimp [U]; ring

theorem loss_bound {K M : ℕ} (hM : 1 ≤ M) (hsmall : M^3 ≤ K) :
    (RectangleActualSelection.loss M:ℝ) ≤ 4*(logSize K M)^3 := by
  have h1 : Nat.log 2 M+1 ≤ Nat.log 2 (M+K)+1 :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right M K))
  have h2 : Nat.log 2 (M^2)+1 ≤ Nat.log 2 (M+K)+1 := by
    apply Nat.succ_le_succ
    apply Nat.log_mono_right
    exact ((pow_le_pow_right₀ hM (show 2 ≤ 3 by decide)).trans hsmall).trans (Nat.le_add_left K M)
  have hn : RectangleActualSelection.loss M ≤ 4*(Nat.log 2 (M+K)+1)^3 := by
    unfold RectangleActualSelection.loss
    calc
      _ ≤ 4*(Nat.log 2 (M+K)+1)^2*(Nat.log 2 (M+K)+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)) h2
      _ = _ := by ring
  unfold logSize
  exact_mod_cast hn

theorem orientation {K M j k : ℕ} {A B : Finset ℕ} (g : Geometry K M A B)
    (hPA : RectangleControlBlocks.Profile K M j (ints A))
    (hPB : RectangleControlBlocks.Profile K M k (ints B)) :
    ((RectangleEnergyUnion.energy (intProd A B)):ℝ)^12 ≤ 
        (RectangleRowNumeric.constant*(logSize K M)^36)*(M:ℝ)^46*
          (scale M j)^2*(scale M k)^4 := by
  let E := ((RectangleEnergyUnion.energy (intProd A B)):ℝ)
  let U := scale M j
  let W := scale M k
  let L := logSize K M
  have hM : (1:ℝ) ≤ M := by exact_mod_cast g.hM
  have hU : (M:ℝ)^3 ≤ U := by
    dsimp [U,scale]
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hW : (M:ℝ)^3 ≤ W := by
    dsimp [W,scale]
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hL : 1 ≤ L := by
    dsimp [L,logSize]
    exact_mod_cast (show 1 ≤ Nat.log 2 (M+K)+1 by omega)
  have hE0 : 0 ≤ E := by positivity
  have hE : E ≤ (M:ℝ)^5+M*(S A B:ℝ) := by
    dsimp only [E]
    exact_mod_cast RectangleActualRows.energy_split g.hA g.hB (fun p hp => (g.pB p hp).1.ne_zero)
  by_cases hS : 0 < S A B
  · obtain ⟨F⟩ := RectangleActualSelection.select g.hM g.hA g.hB
      (fun a ha => ⟨(g.pA a ha).1,(g.pA a ha).2.1⟩)
      (fun b hb => (g.pB b hb).1) g.disj g.wA g.wB hS
    let D := F.band
    let G := D.keys
    let T := F.T
    let N : ℝ := G.card
    let m : ℝ := D.m
    let k' : ℝ := D.k
    let R : ℝ := RectangleActualBudgets.rowCount A B T G
    let Q : ℝ := RectangleActualBudgets.rowCube A B T G
    have hc : (S A B:ℝ) ≤ (RectangleActualSelection.loss M:ℝ)*N*k'*m := by
      dsimp only [N,G,k',m,D]
      exact_mod_cast F.capture
    have hc' : (S A B:ℝ) ≤ 4*L^3*N*k'*m := by
      refine hc.trans ?_
      gcongr
      exact loss_bound g.hM g.hsmall
    have hN : 0 < N := by dsimp only [N]; exact_mod_cast Finset.card_pos.mpr D.nonempty
    have hT : (0:ℝ) < T := by exact_mod_cast (show 0 < F.T from F.hT)
    have hrow := RectangleActualBudgets.holder A B T G D.edge_budget
    have hsize : R ≤ (M:ℝ)*N := by dsimp only [R,N]; exact_mod_cast RectangleActualBudgets.row_count_le (B:=B) g.hA T G
    have hi := RectangleActualBudgets.incidence g T D.k G F.hT F.hTM D.inside
      (fun z hz => (D.per_key z hz).1)
    let C := 8*max M ((2:ℕ)^k)
    have hK : 0 < K := by have := g.hK; omega
    have hCB := RectangleRowInputs.additive_budget (ints B) hK
      ((RectangleFrozenAssembly.ints_card B).le.trans g.hB) g.wB hPB
    have hQc := RectangleActualBudgets.cubic g T C G D.inside hCB
    have hQ' : Q ≤ 32*W*M*(T:ℝ) := by
      have haux : Q ≤ 4*(C:ℝ)*T*(M:ℝ)^3 := by dsimp only [Q]; exact_mod_cast hQc
      refine haux.trans_eq ?_
      simp only [C,Nat.cast_mul,Nat.cast_max,Nat.cast_pow,Nat.cast_ofNat,W,scale]
      ring
    have hWa := D.cube_budget.trans (weight_cube g hPA)
    have hW' : N*k'^3 ≤ (M:ℝ)*(8*U) := by
      have haux : N*k'^3 ≤ 8*(max M ((2:ℕ)^j):ℕ)*(M:ℝ)^3 := by dsimp only [N,k']; exact_mod_cast hWa
      refine haux.trans_eq ?_
      push_cast
      dsimp [U,scale]
      ring
    exact RectangleRowNumeric.finish hM hU hW hL hE0 hE hc' hN hT
      (by positivity : 0 ≤ m) (by positivity : 0 ≤ k') (by positivity : 0 ≤ R) (by positivity : 0 ≤ Q)
      hrow hsize hi hQ' hW'
  · have he : S A B=0 := Nat.eq_zero_of_not_pos hS
    rw [he,Nat.cast_zero,mul_zero,add_zero] at hE
    exact RectangleRowNumeric.small hM hU hW hL hE0
      (hE.trans (by nlinarith only [show 0 ≤ (M:ℝ)^5 by positivity]))

theorem both : RectangleBlockCertificate.RowBounds RectangleRowNumeric.constant 36 := by
  intro K M j k A B hK hM hsmall _ _ hA hB pA pB hPA hPB
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p ha hb
    have h1 := (pA p ha).2.2
    have h2 := (pB p hb).2.1
    omega
  have g : Geometry K M A B := ⟨hK,hM,hsmall,hA,hB,
    (fun a ha => ⟨(pA a ha).1,(pA a ha).2.1,by have := (pA a ha).2.2; omega⟩),
    (fun b hb => ⟨(pB b hb).1,by have := (pB b hb).2.1; omega,(pB b hb).2.2⟩),
    RectangleFrozenAssembly.ints_width A (fun a ha => (pA a ha).2) (by omega : 2*K ≤ K+K),
    RectangleFrozenAssembly.ints_width B (fun b hb => (pB b hb).2) (by omega : 4*K ≤ 3*K+K),
    hAB⟩
  have hE :
      (RectangleProjectiveSplit.solutions A B).card=RectangleEnergyUnion.energy (intProd A B) :=
    (RectangleFrozenTransport.solutions_eq A B pA pB).trans (RectangleFrozenTransport.unscaled_energy A B)
  dsimp only
  rw [hE]
  refine ⟨orientation g hPA hPB,?_⟩
  have hh := orientation g.swap hPB hPA
  rw [RectangleRowRectangle.intProd_comm B A] at hh
  exact hh

theorem proof_local : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (K M : ℕ) (A B : Finset ℕ),
      32 ≤ K → M^25 ≤ K^3 → K^3 < (M+1)^25 →
      A.card = M → B.card = M →
      (∀ p ∈ A, p.Prime ∧ K < p ∧ p ≤ 2*K) →
      (∀ q ∈ B, q.Prime ∧ 3*K < q ∧ q ≤ 4*K) →
      let T := (A.product B).image (fun u => 2*(u.1*u.2))
      let U := T.product T
      (((U.product U).filter (fun u =>
        u.1.1 + u.1.2 = u.2.1 + u.2.2)).card : ℝ)^2 ≤ C*(K : ℝ)^ε*(M : ℝ)^11) :=
  RectangleBlockCertificate.frozen_of_rows (zero_lt_one.trans_le RectangleRowNumeric.constant_one) both

end RectangleFullLocal
