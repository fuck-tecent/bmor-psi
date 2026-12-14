import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDavenportTerminalCount
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticPairMultiplicity
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticFirstRepeated

noncomputable section
namespace KawadaWooley.QuarticDavenport
open Finset MeasureTheory QuarticRanges QuarticFirstRepeated
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

private def phase (p : ℕ × (ℕ × ℕ)) : ℤ := (p.1^4+sum₂ p.2 : ℕ)
private def sendPair (p : ℕ × (ℕ × ℕ)) := (p.1,sum₂ p.2)

private theorem polynomial (P Y x : ℝ) :
    genExpSum (fun _ => 1) phase (dyadic P ×ˢ (dyadic Y ×ˢ dyadic Y)) x =
      block P x*(block Y x)^2 := by
  simp only [phase,genExpSum,block,sum₂,sum_product,one_mul,Nat.cast_add,
    Nat.cast_pow,Int.cast_add,Int.cast_pow,Int.cast_natCast,mul_add,e_add,sq,sum_mul_sum]
  simp only [mul_sum]

private theorem parseval {ι : Type*} (S : Finset ι) (φ : ι → ℤ) :
    (∫ x in (0:ℝ)..1, ‖genExpSum (fun _ => 1) φ S x‖^2) =
      (((S ×ˢ S).filter (fun p => φ p.1=φ p.2)).card:ℝ) := by
  classical
  rw [show 2=2*1 by decide,KawadaWooley.evenMoment_eq_collisions]
  unfold KawadaWooley.phaseCollisions
  congr 1
  apply card_bij (fun x _ => x 0)
  · intro x hx
    obtain ⟨hx,hφ⟩ := mem_filter.mp hx
    have h := Fintype.mem_piFinset.mp hx 0
    simp only [Fin.sum_univ_one,sub_eq_zero] at hφ
    exact mem_filter.mpr ⟨h,hφ⟩
  · intro x hx y hy he;funext i;simpa only [Fin.eq_zero i] using he
  · intro p hp
    obtain ⟨hS,hφ⟩ := mem_filter.mp hp
    refine ⟨fun _ => p,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => hS),?_⟩,rfl⟩
    simp [hφ]

private theorem weighted_energy (P Y L : ℝ) (hL : 0 ≤ L)
    (hm : ∀ a : ℕ, (((dyadic Y ×ˢ dyadic Y).filter (fun p => sum₂ p=a)).card:ℝ) ≤ L) :
    (∫ x in (0:ℝ)..1, ‖block P x*(block Y x)^2‖^2) ≤
      (energyPairs (dyadic P) (sums₂ Y)).card*L^2 := by
  let B := dyadic Y ×ˢ dyadic Y
  let S := dyadic P ×ˢ B
  let Z := (S ×ˢ S).filter (fun p => phase p.1=phase p.2)
  let E := energyPairs (dyadic P) (sums₂ Y)
  let F (p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) := (sendPair p.1,sendPair p.2)
  have hmem (z : ℕ × (ℕ × ℕ)) (hz : z ∈ S) : sendPair z ∈ dyadic P ×ˢ sums₂ Y := by
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨hx,mem_image.mpr ⟨_,hy,rfl⟩⟩
  have hmaps : Set.MapsTo F Z E := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hmem _ hx,hmem _ hy⟩,?_⟩
    change ((p.1.1^4+sum₂ p.1.2:ℕ):ℤ)=((p.2.1^4+sum₂ p.2.2:ℕ):ℤ) at he
    exact Int.ofNat_inj.mp he
  have hf (t : (ℕ × ℕ) × (ℕ × ℕ)) :
      ((Z.filter (fun p => F p=t)).card:ℝ) ≤ L^2 := by
    let A := B.filter (fun p => sum₂ p=t.1.2)
    let A' := B.filter (fun p => sum₂ p=t.2.2)
    have hc : (Z.filter (fun p => F p=t)).card ≤ (A ×ˢ A').card := by
      apply card_le_card_of_injOn (fun p => (p.1.2,p.2.2))
      · intro p hp
        obtain ⟨hz,hz'⟩ := mem_filter.mp hp
        obtain ⟨hp,_⟩ := mem_filter.mp hz
        obtain ⟨hx,hy⟩ := mem_product.mp hp
        exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hx).2,congrArg (fun u => u.1.2) hz'⟩,
          mem_filter.mpr ⟨(mem_product.mp hy).2,congrArg (fun u => u.2.2) hz'⟩⟩
      · intro p hp q hq he
        have h := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
        have h₁ : p.1.1=q.1.1 := congrArg (fun z => z.1.1) h
        have h₂ : p.2.1=q.2.1 := congrArg (fun z => z.2.1) h
        have he' : (p.1.2,p.2.2)=(q.1.2,q.2.2) := he
        obtain ⟨h₃,h₄⟩ := Prod.mk.inj he'
        exact Prod.ext (Prod.ext h₁ h₃) (Prod.ext h₂ h₄)
    calc
      _ ≤ ((A ×ˢ A').card:ℝ) := by exact_mod_cast hc
      _ = (A.card:ℝ)*A'.card := by simp only [card_product,Nat.cast_mul]
      _ ≤ L*L := mul_le_mul (hm _) (hm _) (by positivity) hL
      _ = _ := (sq _).symm
  simp_rw [←polynomial,parseval]
  change (Z.card:ℝ) ≤ E.card*L^2
  rw [card_eq_sum_card_fiberwise hmaps,Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ E,L^2 := sum_le_sum (fun t _ => hf t)
    _ = _ := by simp

/-- The terminal three-term part of Kawada–Wooley (2001), Lemma 4.3,
at the exact exponents (1,6/7,6/7). -/
theorem terminal_diagonal_mean {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 ≤ P →
      (∫ x in (0:ℝ)..1, ‖block P x*(block (P^(6/7:ℝ)) x)^2‖^2) ≤ C*P^(19/7+ε) := by
  obtain ⟨C,hC,hS⟩ := terminal_support (show 0 < ε/2 by positivity)
  obtain ⟨K,hK,hf⟩ := quartic_pair_multiplicity (show 0 < ε/4 by positivity)
  refine ⟨C*K^2,by positivity,?_⟩
  intro P hP
  have hp : 0 < P := by linarith
  let Y := P^(6/7:ℝ)
  have hY : 1 ≤ Y := Real.one_le_rpow hP (by norm_num)
  have hYP : Y ≤ P := by
    dsimp [Y];simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP (show (6/7:ℝ) ≤ 1 by norm_num)
  have hf' (a : ℕ) : (((dyadic Y ×ˢ dyadic Y).filter (fun p => sum₂ p=a)).card:ℝ) ≤ K*P^(ε/4) :=
    (hf Y hY a).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hYP (by positivity)) hK.le)
  calc
    _ ≤ (energyPairs (dyadic P) (sums₂ Y)).card*(K*P^(ε/4))^2 := weighted_energy _ _ _ (by positivity) hf'
    _ ≤ (C*P^(19/7+ε/2))*(K*P^(ε/4))^2 := by gcongr;exact hS P hP
    _ = C*K^2*P^(19/7+ε) := by
      rw [mul_pow,←Real.rpow_natCast (P^(ε/4)) 2,←Real.rpow_mul hp.le]
      calc
        _ = C*K^2*(P^(19/7+ε/2)*P^((ε/4)*(2:ℕ))) := by ring
        _ = _ := by rw [←Real.rpow_add hp,show (19/7+ε/2)+(ε/4)*(2:ℕ)=19/7+ε by norm_num; ring]

/-- The terminal member of the four nested actual ranges in Kawada and
Wooley, “On the Waring–Goldbach problem for fourth and fifth powers”,
Proc. London Math. Soc. (3) 83 (2001), 1–50, Lemma 4.3,
doi:10.1112/plms/83.1.1. -/
theorem terminal_range_mean {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 ≤ P →
      (∫ x in (0:ℝ)..1, ‖fj P 3 x*(fj P 4 x)^2‖^2) ≤ C*(size P 3)^(19/7+ε) := by
  obtain ⟨C,hC,hm⟩ := terminal_diagonal_mean hε
  refine ⟨C,hC,?_⟩
  intro P hp
  have hscale : (size P 3)^(6/7:ℝ) = size P 4 := by
    unfold size
    rw [←Real.rpow_mul (zero_le_one.trans hp)]
    congr 1
    norm_num [rangeExponent]
  have h := hm _ (size_ge_one hp 3)
  rw [hscale] at h
  simpa only [block,fj] using h

end KawadaWooley.QuarticDavenport
