import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleControlBlocks
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleFrozenTransport
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleExactEnd
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleScaleLogs

namespace RectangleFrozenAssembly
open Finset

def ints (X : Finset ℕ) : Finset ℤ := X.image (fun n : ℕ => (n:ℤ))

theorem ints_card (X : Finset ℕ) : (ints X).card=X.card := by
  apply Finset.card_image_of_injective
  exact Nat.cast_injective

theorem ints_width (X : Finset ℕ) {l u K : ℕ}
    (hu : ∀ x∈X,l < x ∧ x ≤ u) (h : u ≤ l+K) :
    ∀ x∈ints X,∀ y∈ints X,y-x < (K:ℤ) := by
  intro x hx y hy
  simp only [ints] at hx hy
  obtain ⟨x,hxX,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y,hyX,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hx₁,hx₂⟩ := hu x hxX
  obtain ⟨hy₁,hy₂⟩ := hu y hyX
  omega



theorem ints_lower {A X : Finset ℤ} (h : X⊆A) (hn : ∀ x∈A,(0:ℤ) ≤ x) :
    ints (X.image Int.toNat)=X := by
  unfold ints
  rw [Finset.image_image]
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hz
    change ((x.toNat:ℕ):ℤ)=z at he
    rw [Int.toNat_of_nonneg (hn _ (h hx))] at he
    exact he ▸ hx
  · intro hz
    exact Finset.mem_image.mpr ⟨z,hz,Int.toNat_of_nonneg (hn _ (h hz))⟩

theorem ints_nonnegative (A : Finset ℕ) : ∀ x∈ints A,(0:ℤ) ≤ x := by
  intro x hx
  unfold ints at hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  positivity

theorem from_inner {A : Finset ℕ} {X : Finset ℤ} (h : X⊆ints A) :
    X.image Int.toNat⊆A := by
  intro n hn
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
  have hm := h hx
  unfold ints at hm
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
  simpa using ha

theorem small_scale {K M : ℕ} (hM : 1 ≤ M) (h : M^25 ≤ K^3) : M^3 ≤ K := by
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (Nat.zero_le K)
  calc
    _ = M^9 := by ring
    _ ≤ M^25 := pow_le_pow_right₀ hM (by decide)
    _ ≤ _ := h

def BlockCertificate (C : ℝ) (d : ℕ) : Prop :=
  ∀ (K M j k : ℕ) (A B : Finset ℕ),
    32 ≤ K → 1 ≤ M → M^3 ≤ K →
    j ≤ Nat.log 2 (M^2) → k ≤ Nat.log 2 (M^2) →
    A.card ≤ M → B.card ≤ M →
    (∀ p∈A,p.Prime ∧ K<p ∧ p ≤ 2*K) →
    (∀ q∈B,q.Prime ∧ 3*K<q ∧ q ≤ 4*K) →
    RectangleControlBlocks.Profile K M j (ints A) →
    RectangleControlBlocks.Profile K M k (ints B) →
    ((RectangleProjectiveSplit.solutions A B).card:ℝ)^42 ≤ C*((Nat.log 2 (M+K)+1:ℕ):ℝ)^d*(M:ℝ)^230


theorem assuming_block_certificates (C : ℝ) (d : ℕ)
    (hC : 0<C) (cert : BlockCertificate C d) : (by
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
        u.1.1 + u.1.2 = u.2.1 + u.2.2)).card : ℝ)^2 ≤ C*(K : ℝ)^ε*(M : ℝ)^11) := by
  classical
  intro ε hε
  let c : ℝ := 11/Real.log 2
  have hc : 0<c := div_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨D,hD,hfinish⟩ := RectangleExactEnd.stronger_statement (336+d)
    (C*c^(336+d)) (by positivity)
  refine ⟨D,hD,?_⟩
  intro K M A B hK hsc hUpper hAc hBc hA hB
  have hM : 1 ≤ M := by
    by_contra! hn
    have hz : M=0 := by omega
    simp [hz] at hUpper
    have hp : 0<K := by omega
    have hbig : 0<K^3 := pow_pos hp _
    omega
  have hK' : 0<K := by omega
  have hMK := small_scale hM hsc
  let V := RectangleFrozenTransport.intProd A B
  have hA' : (ints A).card ≤ M := (ints_card A).le.trans hAc.le
  have hB' : (ints B).card ≤ M := (ints_card B).le.trans hBc.le
  have hwA := ints_width A (fun p hp => (hA p hp).2)
    (by omega : 2*K ≤ K+K)
  have hwB := ints_width B (fun p hp => (hB p hp).2)
    (by omega : 4*K ≤ 3*K+K)
  obtain ⟨F⟩ := RectangleControlBlocks.blocks hK' (ints A) hA' hwA
  obtain ⟨G⟩ := RectangleControlBlocks.blocks hK' (ints B) hB' hwB
  let N := Nat.log 2 (M^2)
  let J := Finset.range (N+1)
  let a (i : ℕ) := (F.part i).image Int.toNat
  let b (j : ℕ) := (G.part j).image Int.toNat
  have ha (i : ℕ) : a i⊆A := from_inner (F.in_parent i)
  have hb (j : ℕ) : b j⊆B := from_inner (G.in_parent j)
  have hIa (i : ℕ) : ints (a i)=F.part i :=
    ints_lower (F.in_parent i) (ints_nonnegative A)
  have hIb (j : ℕ) : ints (b j)=G.part j :=
    ints_lower (G.in_parent j) (ints_nonnegative B)
  have hcA : ∀ p∈A,∃ i∈J,p∈a i := by
    intro p hp
    obtain ⟨i,hi,hp'⟩ := F.covers (p:ℤ) (Finset.mem_image_of_mem _ hp)
    exact ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),by
      simpa [a] using Finset.mem_image_of_mem Int.toNat hp'⟩
  have hcB : ∀ q∈B,∃ i∈J,q∈b i := by
    intro q hq
    obtain ⟨i,hi,hq'⟩ := G.covers (q:ℤ) (Finset.mem_image_of_mem _ hq)
    exact ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),by
      simpa [b] using Finset.mem_image_of_mem Int.toNat hq'⟩
  have hV := RectangleFrozenTransport.rectangle_cover J J A B a b hcA hcB
  let q (ij : ℕ×ℕ) := RectangleEnergyUnion.energy (RectangleFrozenTransport.intProd (a ij.1) (b ij.2))
  have hJ : (0:ℕ)∈J := Finset.mem_range.mpr (Nat.succ_pos _)
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (J×ˢJ) q
    ⟨(0,0),Finset.mem_product.mpr ⟨hJ,hJ⟩⟩
  have hh := RectangleEnergyUnion.cover_energy (J×ˢJ)
    (fun ij => RectangleFrozenTransport.intProd (a ij.1) (b ij.2)) V (q i) hV hmax
  let U := RectangleEnergyUnion.energy V
  let L := ((Nat.log 2 (M+K)+1:ℕ):ℝ)
  let H := Real.log (4*(M:ℝ))
  have eqL : (J.card:ℝ)=((Nat.log 2 (M^2)+1:ℕ):ℝ) := by simp [J,N]
  obtain ⟨hqL,hJL⟩ := RectangleScaleLogs.frozen_log_controls hM hUpper
  have hL : L ≤ c*H := hqL
  have hJr : (J.card:ℝ) ≤ c*H := by rwa [eqL]
  have hI := Finset.mem_product.mp hi
  have hi1 : i.1 ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hI.1)
  have hi2 : i.2 ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hI.2)
  have haI : (a i.1).card ≤ M := (Finset.card_le_card (ha i.1)).trans hAc.le
  have hbI : (b i.2).card ≤ M := (Finset.card_le_card (hb i.2)).trans hBc.le
  have hRa : ∀ p∈a i.1,p.Prime ∧ K<p ∧ p ≤ 2*K := fun p hp=>hA p (ha _ hp)
  have hRb : ∀ p∈b i.2,p.Prime ∧ 3*K<p ∧ p ≤ 4*K := fun p hp=>hB p (hb _ hp)
  have hPrA : RectangleControlBlocks.Profile K M i.1 (ints (a i.1)) := by
    rw [hIa]
    exact F.property _
  have hPrB : RectangleControlBlocks.Profile K M i.2 (ints (b i.2)) := by
    rw [hIb]
    exact G.property _
  have hcert := cert K M i.1 i.2 (a i.1) (b i.2) hK hM hMK hi1 hi2 haI hbI hRa hRb hPrA hPrB
  rw [RectangleFrozenTransport.solutions_eq _ _ hRa hRb,
    RectangleFrozenTransport.unscaled_energy] at hcert
  have hcert' : (q i:ℝ)^42 ≤ C*L^d*(M:ℝ)^230 := hcert
  have hh' : (U:ℝ) ≤ ((J.card:ℝ)*(J.card:ℝ))^4*(q i:ℝ) := by
    rw [← Nat.cast_mul]
    exact_mod_cast (by simpa only [Finset.card_product] using hh)
  have hp : (U:ℝ)^42 ≤ (C*c^(336+d))*H^(336+d)*(M:ℝ)^230 := by
    calc
      _ ≤ (((J.card:ℝ)*(J.card:ℝ))^4*(q i:ℝ))^42 :=
        pow_le_pow_left₀ (by positivity) hh' 42
      _ = (J.card:ℝ)^336*(q i:ℝ)^42 := by ring
      _ ≤ (c*H)^336*(C*(c*H)^d*(M:ℝ)^230) := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by positivity) hJr 336
        · exact hcert'.trans (by gcongr)
        · positivity
        · positivity
      _ = _ := by rw [mul_pow,mul_pow,pow_add,pow_add]; ring
  have hfinal := hfinish (M:ℝ) (U:ℝ) (by exact_mod_cast hM) (by positivity) hp
  have hM0 : 0 ≤ (M:ℝ) := by positivity
  have hKε : (1:ℝ) ≤ (K:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ K by omega)) hε.le
  have he := RectangleFrozenTransport.frozen_count A B
  dsimp only at he ⊢
  rw [he]
  calc
    _ ≤ D*(M:ℝ)^11 := hfinal
    _ = D*1*(M:ℝ)^11 := by simp
    _ ≤ _ := by gcongr

end RectangleFrozenAssembly
