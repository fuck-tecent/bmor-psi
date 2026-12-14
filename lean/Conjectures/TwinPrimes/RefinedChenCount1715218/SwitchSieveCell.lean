import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchOuterFinish
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedChars
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchLayerGeometry
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSieveColumn
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartSieveScale

open Finset Real
open ChenSwitch

namespace ChenTriangle

noncomputable def geoLow (ρ : ℝ) (i : ℕ) : ℕ := ⌈geoBase ρ i⌉₊ - 1
noncomputable def geoHigh (ρ : ℝ) (i : ℕ) : ℕ := ⌈ρ*geoBase ρ i⌉₊ - 1

theorem geoPrimes_eq {ρ : ℝ} (hρ : 1 < ρ) (i : ℕ) :
    geoPrimes ρ i = (Ioc (geoLow ρ i) (geoHigh ρ i)).filter Nat.Prime := by
  classical
  have hρ' : 0 < ρ := zero_lt_one.trans hρ
  have hb : 0 < geoBase ρ i := by unfold geoBase; positivity
  have hn : 0 < ⌈geoBase ρ i⌉₊ := Nat.ceil_pos.mpr hb
  have hm : 0 < ⌈ρ*geoBase ρ i⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hl (n : ℕ) : geoLow ρ i < n ↔ geoBase ρ i ≤ n := by
    unfold geoLow
    rw [← Nat.ceil_le]
    omega
  have hu (n : ℕ) : n ≤ geoHigh ρ i ↔ (n:ℝ) < ρ*geoBase ρ i := by
    unfold geoHigh
    rw [← Nat.lt_ceil]
    omega
  ext n
  simp only [mem_geoPrimes hρ, mem_filter, mem_Ioc, hl, hu]
  constructor
  · rintro ⟨hn,hi⟩
    rw [← hi]
    exact ⟨geoKey_bounds hρ hn.pos,hn⟩
  · rintro ⟨⟨hl,hu⟩,hn⟩
    refine ⟨hn,?_⟩
    have hi₀ := log_pos hρ
    have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn.pos
    unfold geoKey
    apply Nat.floor_eq_on_Ico i
    rw [Set.mem_Ico, le_div_iff₀ hi₀, div_lt_iff₀ hi₀]
    have hb₀ : log (geoBase ρ i) = i*log ρ := by simp only [geoBase, log_exp]
    have hb₁ : log (ρ*geoBase ρ i) = ((i:ℝ)+1)*log ρ := by
      rw [log_mul hρ'.ne' hb.ne', hb₀]
      ring
    exact ⟨hb₀ ▸ log_le_log hb hl, hb₁ ▸ log_lt_log hn₀ hu⟩

theorem geo_mesh_bounds {ρ : ℝ} {i : ℕ} (hρ : 1 < ρ) (hρ' : ρ ≤ 101/100)
    (hb : 100 ≤ geoBase ρ i) :
    let N := geoLow ρ i
    let V := geoHigh ρ i
    (99/100:ℝ)*geoBase ρ i ≤ N ∧ (N:ℝ) ≤ geoBase ρ i ∧
      N ≤ V ∧ V ≤ 2*N := by
  intro N V
  have hp : 0 < geoBase ρ i := by linarith
  have hp' : 0 < ρ*geoBase ρ i := by positivity
  have hn : 0 < ⌈geoBase ρ i⌉₊ := Nat.ceil_pos.mpr hp
  have hv : 0 < ⌈ρ*geoBase ρ i⌉₊ := Nat.ceil_pos.mpr hp'
  have hn₀ := Nat.le_ceil (geoBase ρ i)
  have hn₁ := Nat.ceil_lt_add_one hp.le
  have hv₁ := Nat.ceil_lt_add_one hp'.le
  have hn' : (N:ℝ) = ⌈geoBase ρ i⌉₊ - 1 := by
    unfold N geoLow
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hv' : (V:ℝ) = ⌈ρ*geoBase ρ i⌉₊ - 1 := by
    unfold V geoHigh
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hmul := mul_le_mul_of_nonneg_right hρ' hp.le
  refine ⟨by linarith,by linarith,?_,?_⟩
  · have h := Nat.ceil_mono (show geoBase ρ i ≤ ρ*geoBase ρ i by nlinarith)
    exact Nat.sub_le_sub_right h 1
  · exact_mod_cast (show (V:ℝ) ≤ 2*(N:ℝ) by linarith)

noncomputable def longLow (ρ : ℝ) (j k : ℕ) : ℕ := ⌊geoBase ρ j * geoBase ρ k⌋₊

theorem longLow_bounds {ρ : ℝ} {j k : ℕ} (hρ : 1 < ρ) (hρ' : ρ ≤ 101/100)
    (hb : 100 ≤ geoBase ρ j * geoBase ρ k) :
    let M := longLow ρ j k
    (99/100:ℝ)*(geoBase ρ j*geoBase ρ k) ≤ M ∧ (M:ℝ) ≤ geoBase ρ j*geoBase ρ k ∧
      (geoPrimes ρ j ×ˢ geoPrimes ρ k).image (fun p => p.1*p.2) ⊆ Icc M (2*M) := by
  intro M
  have hp : 0 ≤ geoBase ρ j * geoBase ρ k := by linarith
  have hM : (M:ℝ) ≤ geoBase ρ j * geoBase ρ k := Nat.floor_le hp
  have hz := Nat.lt_floor_add_one (geoBase ρ j*geoBase ρ k)
  have hM' : (99/100:ℝ)*(geoBase ρ j*geoBase ρ k) ≤ M := by
    change _ ≤ (⌊geoBase ρ j*geoBase ρ k⌋₊:ℝ)
    linarith
  refine ⟨hM',hM,?_⟩
  intro m hm
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hm
  obtain ⟨ha,hak⟩ := (mem_geoPrimes hρ).mp (mem_product.mp hab).1
  obtain ⟨hb,hbk⟩ := (mem_geoPrimes hρ).mp (mem_product.mp hab).2
  obtain ⟨hal,hau⟩ := hak ▸ geoKey_bounds hρ ha.pos
  obtain ⟨hbl,hbu⟩ := hbk ▸ geoKey_bounds hρ hb.pos
  have hlow : (M:ℝ) ≤ (a:ℝ)*b := hM.trans (mul_le_mul hal hbl (by unfold geoBase; positivity) (Nat.cast_nonneg _))
  have hhigh : (a:ℝ)*b ≤ 2*(M:ℝ) := by
    calc
      _ ≤ (ρ*geoBase ρ j)*(ρ*geoBase ρ k) :=
        mul_le_mul hau.le hbu.le (Nat.cast_nonneg _) (by unfold geoBase; positivity)
      _ = ρ^2*(geoBase ρ j*geoBase ρ k) := by ring
      _ ≤ (103/100:ℝ)*(geoBase ρ j*geoBase ρ k) := by
        apply mul_le_mul_of_nonneg_right _ hp
        nlinarith [sq_nonneg (ρ-101/100),mul_nonneg (sub_nonneg.mpr hρ') (show 0 ≤ ρ+101/100 by linarith)]
      _ ≤ _ := by linarith
  exact mem_Icc.mpr ⟨by exact_mod_cast hlow,by exact_mod_cast hhigh⟩

theorem short_exponent_clamp {X N : ℕ} (hX : 1 < (X:ℝ)) (hN : 0 < N)
    {a b : ℝ} (ha : a ≤ 0 ∨ (X:ℝ)^a ≤ N) (hb : (N:ℝ) ≤ (X:ℝ)^b) :
    let t := log N / log X
    a ≤ t ∧ t ≤ b ∧ (X:ℝ)^t = N := by
  intro t
  have hl := log_pos hX
  have hX₀ := zero_lt_one.trans hX
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  refine ⟨?_,?_,?_⟩
  · rcases ha with ha|ha
    · exact ha.trans (div_nonneg (log_nonneg hN₁) hl.le)
    · have hh := log_le_log (rpow_pos_of_pos hX₀ _) ha
      rw [log_rpow hX₀] at hh
      exact (le_div_iff₀ hl).mpr (by linarith)
  · have hh := log_le_log hN₀ hb
    rw [log_rpow hX₀] at hh
    exact (div_le_iff₀ hl).mpr (by linarith)
  · unfold t
    rw [rpow_def_of_pos hX₀, mul_div_cancel₀ _ hl.ne', exp_log hN₀]

theorem mesh_product_scale {X n₁ n₂ n₃ : ℕ} {ρ A B C : ℝ}
    (hρ : 1 < ρ)
    (hB : 0 < B) (hC : 0 < C)
    (ha : A ≤ n₁) (hb : B ≤ n₂) (hc : C ≤ n₃)
    (ha' : (n₁:ℝ) < ρ*A) (hb' : (n₂:ℝ) < ρ*B) (hc' : (n₃:ℝ) < ρ*C)
    (hXZ : (X:ℝ)/(log (X:ℝ))^5 < (n₁:ℝ)*n₂*n₃)
    (hXZ' : (n₁:ℝ)*n₂*n₃ ≤ X+2) :
    let Y := ⌈A*B*C⌉₊
    (X:ℝ)/(log (X:ℝ))^5 / ρ^3 ≤ Y ∧ (Y:ℝ) ≤ X+2 := by
  intro Y
  have hρ0 : 0 < ρ := by linarith
  have hlow : A*B*C ≤ (n₁:ℝ)*n₂*n₃ := by gcongr
  have hhigh : (n₁:ℝ)*n₂*n₃ < ρ^3*(A*B*C) := by
    calc
      _ < (ρ*A)*(ρ*B)*(ρ*C) := by gcongr
      _ = _ := by ring
  constructor
  · have hle : A*B*C ≤ (Y:ℝ) := Nat.le_ceil _
    apply (div_le_iff₀ (by positivity : 0<ρ^3)).mpr
    exact (hXZ.trans hhigh).le.trans (by rw [mul_comm (Y:ℝ)]; gcongr)
  · have h : A*B*C ≤ ((X+2:ℕ):ℝ) := by exact_mod_cast hlow.trans hXZ'
    have h' : Y ≤ X+2 := Nat.ceil_le.mpr h
    exact_mod_cast h'

theorem mesh_nm {X N M : ℕ} {A B : ℝ} (hA : 100 ≤ A) (hB : 100 ≤ B)
    (hN : (99/100:ℝ)*A ≤ N) (hN' : (N:ℝ) ≤ A)
    (hM : (99/100:ℝ)*B ≤ M) (hM' : (M:ℝ) ≤ B)
    (hX : X = ⌈A*B⌉₊) : (X:ℝ)/3 ≤ (N:ℝ)*M ∧ (N:ℝ)*M ≤ 2*(X:ℝ) := by
  have hp : 0 ≤ A*B := by positivity
  have hX' : A*B ≤ (X:ℝ) := hX ▸ Nat.le_ceil _
  have hX'' : (X:ℝ) < A*B+1 := hX ▸ Nat.ceil_lt_add_one hp
  have hprod : 10000 ≤ A*B := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  have hl : (99/100:ℝ)*A*((99/100:ℝ)*B) ≤ (N:ℝ)*M :=
    mul_le_mul hN hM (by positivity) (Nat.cast_nonneg _)
  exact ⟨by nlinarith, (mul_le_mul hN' hM' (Nat.cast_nonneg _) (by positivity)).trans (by linarith)⟩

end ChenTriangle

end PartSieveScale

section PartSieveProduct

open Finset Real ChenSwitch
open scoped BigOperators

namespace ChenTriangle

theorem geoPrimes_strict {ρ : ℝ} {i j a b : ℕ} (hρ : 1 < ρ) (hij : i < j)
    (ha : a ∈ geoPrimes ρ i) (hb : b ∈ geoPrimes ρ j) : a < b := by
  obtain ⟨ha,hai⟩ := (mem_geoPrimes hρ).mp ha
  obtain ⟨hb,hbi⟩ := (mem_geoPrimes hρ).mp hb
  by_contra! h
  have hh := geoKey_mono hρ hb.pos h
  rw [hai,hbi] at hh
  omega

theorem prime_product_injective {A B : Finset ℕ}
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime) (hAB : Disjoint A B) :
    Set.InjOn (fun p : ℕ × ℕ => p.1*p.2) ↑(A ×ˢ B) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  change a*b = c*d at h
  have hac : a ∣ c*d := h ▸ dvd_mul_right a b
  rcases (hA a ha).dvd_mul.mp hac with hca | hda
  · have he := (Nat.prime_dvd_prime_iff_eq (hA a ha) (hA c hc)).mp hca
    subst c
    have he : b=d := Nat.eq_of_mul_eq_mul_left (hA a ha).pos h
    subst d
    rfl
  · have he := (Nat.prime_dvd_prime_iff_eq (hA a ha) (hB d hd)).mp hda
    exact False.elim ((disjoint_left.mp hAB ha) (he.symm ▸ hd))

noncomputable def cofactor (A B : Finset ℕ) : Finset ℕ :=
  (A ×ˢ B).image (fun p => p.1*p.2)

theorem cofactor_card {A B : Finset ℕ}
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime) (hAB : Disjoint A B) :
    (cofactor A B).card = A.card*B.card := by
  rw [cofactor,card_image_of_injOn (prime_product_injective hA hB hAB),card_product]

theorem cofactor_selected_card {I J K : Finset ℕ}
    (hJ : ∀ p ∈ J, p.Prime) (hK : ∀ p ∈ K, p.Prime) (hJK : Disjoint J K) :
    ((I ×ˢ (J ×ˢ K)).filter (fun p => (tripleProduct p-2).Prime)).card =
      ((I ×ˢ cofactor J K).filter (fun p => (p.1*p.2-2).Prime)).card := by
  classical
  let f (z : PrimeTriple) := (z.1,z.2.1*z.2.2)
  let P := (I ×ˢ (J ×ˢ K)).filter (fun p => (tripleProduct p-2).Prime)
  have hmap : P.image f =
      (I ×ˢ cofactor J K).filter (fun p => (p.1*p.2-2).Prime) := by
    ext z
    constructor
    · rintro hz
      obtain ⟨⟨a,b,c⟩,hm,rfl⟩ := mem_image.mp hz
      obtain ⟨hn,hp⟩ := mem_filter.mp hm
      obtain ⟨ha,hbc⟩ := mem_product.mp hn
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_image.mpr ⟨(b,c),hbc,rfl⟩⟩,
        by simpa only [f,tripleProduct,mul_assoc] using hp⟩
    · rintro hz
      obtain ⟨hn,hp⟩ := mem_filter.mp hz
      obtain ⟨ha,hbc⟩ := mem_product.mp hn
      obtain ⟨⟨b,c⟩,hbc,he⟩ := mem_image.mp hbc
      refine mem_image.mpr ⟨(z.1,b,c),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hbc⟩,?_⟩,?_⟩
      · simpa only [tripleProduct,mul_assoc,he] using hp
      · exact Prod.ext rfl he
  rw [← hmap]
  symm
  apply card_image_of_injOn
  intro a ha b hb he
  have hab := congrArg Prod.fst he
  have hprod := congrArg Prod.snd he
  have hax := (mem_product.mp (mem_filter.mp ha).1).2
  have hbx := (mem_product.mp (mem_filter.mp hb).1).2
  exact Prod.ext hab (prime_product_injective hJ hK hJK hax hbx hprod)

end ChenTriangle

end PartSieveProduct

section PartSieveRelative

open Real Filter Finset ChenSwitch
open scoped Topology

namespace ChenTriangle

theorem shape_shrink {δ t t' q r s : ℝ} (h : SieveColumns δ t q r s)
    (hclose : |t'-t| ≤ δ/4) :
    SieveColumns (δ/2) t' q r s := by
  obtain ⟨ha,hb⟩ := abs_le.mp hclose
  exact ⟨by linarith [h.1],by linarith [h.2.1],by linarith [h.2.2]⟩

theorem shape_rescale {δ t t' q r s η : ℝ} (h : SieveColumns δ t q r s)
    (hclose : |t'-t| ≤ η) (hη : 0 ≤ η) (hd : 18*η ≤ δ) :
    SieveColumns (δ/2) t' (q+η) (r+η) (s+η) := by
  obtain ⟨ha,hb⟩ := abs_le.mp hclose
  exact ⟨by linarith [h.1],by linarith [h.2.1],by linarith [h.2.2]⟩

theorem power_rescale {X Y : ℕ} {a η : ℝ} (hX : 1 < (X:ℝ)) (hY : 1 < (Y:ℝ))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hnear : |log (Y:ℝ)/log (X:ℝ)-1| ≤ η/2) :
    (X:ℝ)^a ≤ (Y:ℝ)^(a+η) := by
  have hx := zero_lt_one.trans hX
  have hy := zero_lt_one.trans hY
  have hL := log_pos hX
  obtain ⟨h₁,h₂⟩ := abs_le.mp hnear
  have h₁' : 1-η/2 ≤ log (Y:ℝ)/log (X:ℝ) := by linarith
  have hm := mul_le_mul_of_nonneg_left h₁' (show 0 ≤ a+η by positivity)
  have hpos : 0 ≤ (1-a)*η := mul_nonneg (sub_nonneg.mpr ha') hη
  have hpos' : 0 ≤ (1-η)*η := mul_nonneg (sub_nonneg.mpr hη') hη
  have he : a ≤ (a+η)*(log (Y:ℝ)/log (X:ℝ)) := by nlinarith
  have hp := mul_le_mul_of_nonneg_right he hL.le
  have hl : (a+η)*(log (Y:ℝ)/log (X:ℝ))*log (X:ℝ) = (a+η)*log (Y:ℝ) := by
    rw [mul_assoc,div_mul_cancel₀ _ hL.ne']
  rw [hl] at hp
  rw [rpow_def_of_pos hx,rpow_def_of_pos hy]
  exact exp_le_exp.mpr (by nlinarith)

theorem exponent_change {X Y n : ℕ} {η : ℝ} (hX : 1 < (X:ℝ)) (hY : 1 < (Y:ℝ))
    (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hn : n ≤ X) (hn₀ : 0 < n)
    (hnear : |log (Y:ℝ)/log (X:ℝ)-1| ≤ η/2) :
    |exponent X n - exponent Y n| ≤ η := by
  have hLX := log_pos hX
  have hLY := log_pos hY
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn₀
  have hx : log (n:ℝ) ≤ log (X:ℝ) := log_le_log (by positivity) (by exact_mod_cast hn)
  have hx0 := log_nonneg hn'
  have he : (log (X:ℝ))/2 ≤ log (Y:ℝ) := by
    have h' : 1/2 ≤ log (Y:ℝ)/log (X:ℝ) := by linarith [(abs_le.mp hnear).1]
    have hh := (le_div_iff₀ hLX).mp h'
    linarith
  have hratio : |log (Y:ℝ)-log (X:ℝ)| ≤ η/2*log (X:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hnear hLX.le
    have h₀ : log (Y:ℝ)/log (X:ℝ)-1=(log (Y:ℝ)-log (X:ℝ))/log (X:ℝ) := by
      field_simp
    rwa [h₀, abs_div, abs_of_pos hLX, div_mul_cancel₀ _ hLX.ne'] at hh
  unfold exponent
  rw [div_sub_div _ _ hLX.ne' hLY.ne', mul_comm (log (X:ℝ)) (log (n:ℝ)), ← mul_sub, abs_div, abs_mul,
    abs_of_nonneg hx0, abs_of_pos (mul_pos hLX hLY)]
  apply (div_le_iff₀ (mul_pos hLX hLY)).mpr
  calc
    _ ≤ log (X:ℝ)*(η/2*log (X:ℝ)) := mul_le_mul hx hratio (abs_nonneg _) hLX.le
    _ = (η*log (X:ℝ))*(log (X:ℝ)/2) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he (mul_nonneg hη hLX.le)

end ChenTriangle

end PartSieveRelative

section PartSieveCellGeometry

open Filter Finset Real ChenSwitch
open scoped Classical

namespace ChenTriangle

/-- Move the chosen prime to the short column. The other two retain their order. -/
def shortLane (lane : Fin 3) (i : PrimeTriple) : PrimeTriple :=
  match lane.val with
  | 0 => i
  | 1 => (i.2.1,i.1,i.2.2)
  | _ => (i.2.2,i.1,i.2.1)

theorem shortLane_mem (lane : Fin 3) {ρ : ℝ} {i w : PrimeTriple}
    (hw : w ∈ geoBox ρ i) : shortLane lane w ∈ geoBox ρ (shortLane lane i) := by
  fin_cases lane <;> simp only [shortLane, geoBox, mem_product] at hw ⊢
  all_goals tauto

theorem shortLane_product (lane : Fin 3) (w : PrimeTriple) :
    tripleProduct (shortLane lane w) = tripleProduct w := by
  fin_cases lane <;> simp only [shortLane, tripleProduct] <;> ac_rfl

theorem shortLane_inWindow (lane : Fin 3) {X Y : ℕ} {w : PrimeTriple}
    (hw : InWindow X Y w) : InWindow X Y (shortLane lane w) := by
  simpa only [InWindow, shortLane_product] using hw

theorem shortLane_long_ne (lane : Fin 3) {i : PrimeTriple}
    (h₁ : i.1 < i.2.1) (h₂ : i.2.1 < i.2.2) :
    (shortLane lane i).2.1 ≠ (shortLane lane i).2.2 := by
  fin_cases lane <;> simp only [shortLane] <;> omega

private theorem angle_ranges {a v : ℝ} (h₁ : 2/7 ≤ a) (h₂ : a ≤ 1/3)
    (h₃ : 0 ≤ v) (h₄ : v ≤ 1) :
    2/7 ≤ angleB a v ∧ angleB a v ≤ 3/7 ∧ 2/7 ≤ angleC a v ∧ angleC a v ≤ 3/7 := by
  have hspan : 0 ≤ span a := by unfold span; linarith
  have hl := mul_nonneg h₃ hspan
  have hu := mul_le_of_le_one_left hspan h₄
  unfold span at hl hu
  dsimp only [angleC, angleB, span]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem AngleCell.bounds_two_sevenths (cell : AngleCell) :
    2/7 ≤ cell.bLo ∧ cell.bHi ≤ 3/7 ∧ 2/7 ≤ cell.cLo ∧ cell.cHi ≤ 3/7 := by
  obtain ⟨h₁,_,_,_⟩ := angle_ranges cell.lower_a (cell.ordered_a.trans cell.upper_a)
    cell.lower_v (cell.ordered_v.trans cell.upper_v)
  obtain ⟨h₂,_,_,_⟩ := angle_ranges (cell.lower_a.trans cell.ordered_a) cell.upper_a
    cell.lower_v (cell.ordered_v.trans cell.upper_v)
  obtain ⟨_,h₃,_,_⟩ := angle_ranges cell.lower_a (cell.ordered_a.trans cell.upper_a)
    (cell.lower_v.trans cell.ordered_v) cell.upper_v
  obtain ⟨_,h₄,h₆,_⟩ := angle_ranges (cell.lower_a.trans cell.ordered_a) cell.upper_a
    (cell.lower_v.trans cell.ordered_v) cell.upper_v
  obtain ⟨_,_,_,h₇⟩ := angle_ranges cell.lower_a (cell.ordered_a.trans cell.upper_a)
    cell.lower_v (cell.ordered_v.trans cell.upper_v)
  exact ⟨le_min h₁ h₂,max_le h₃ h₄,h₆,h₇⟩

theorem geo_exponent_bounds {ρ ε : ℝ} (hρ : 1 < ρ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (cell : AngleCell) (i w z : PrimeTriple),
      w ∈ geoBox ρ i → InWindow X 0 w → HasAngle cell X w → z ∈ geoBox ρ i →
      let bounded := fun p => 2/7-ε ≤ exponent X p ∧ exponent X p ≤ 3/7+ε
      bounded z.1 ∧ bounded z.2.1 ∧ bounded z.2.2 := by
  filter_upwards [geoCellExponentBounds (ρ:=ρ) hρ hε] with X h
  intro cell i w z hw hi ha hz
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h 0 cell i w z hw hi ha hz
  obtain ⟨hb₁,hb₂,hc₁,hc₂⟩ := AngleCell.bounds_two_sevenths cell
  dsimp only
  exact ⟨⟨by linarith [cell.lower_a],by linarith [cell.upper_a]⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem geoBox_factor_range {ρ : ℝ} (hρ : 1 < ρ) {i w : PrimeTriple}
    (hw : w ∈ geoBox ρ i) :
    (∀ p ∈ geoPrimes ρ i.1, p.Prime) ∧
    (geoBase ρ i.1 ≤ (w.1:ℝ) ∧ (w.1:ℝ) < ρ*geoBase ρ i.1) ∧
    (geoBase ρ i.2.1 ≤ (w.2.1:ℝ) ∧ (w.2.1:ℝ) < ρ*geoBase ρ i.2.1) ∧
    (geoBase ρ i.2.2 ≤ (w.2.2:ℝ) ∧ (w.2.2:ℝ) < ρ*geoBase ρ i.2.2) := by
  obtain ⟨ha,hbc⟩ := mem_product.mp hw
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  have atom (j p : ℕ) (h : p ∈ geoPrimes ρ j) :
      geoBase ρ j ≤ (p:ℝ) ∧ (p:ℝ) < ρ*geoBase ρ j := by
    obtain ⟨hp,he⟩ := (mem_geoPrimes hρ).mp h
    exact he ▸ geoKey_bounds hρ hp.pos
  exact ⟨fun p hp => ((mem_geoPrimes hρ).mp hp).1,atom _ _ ha,atom _ _ hb,atom _ _ hc⟩

end ChenTriangle

end PartSieveCellGeometry

section PartSieveCellScale

open Filter Finset Real ChenSwitch
open scoped Classical

namespace ChenTriangle

noncomputable def geoLocalScale (ρ : ℝ) (i : PrimeTriple) : ℕ :=
  ⌈geoBase ρ i.1 * (geoBase ρ i.2.1 * geoBase ρ i.2.2)⌉₊

noncomputable def geoLong (ρ : ℝ) (i : PrimeTriple) : Finset ℕ :=
  cofactor (geoPrimes ρ i.2.1) (geoPrimes ρ i.2.2)

structure GeoLocalBounds (ρ ε : ℝ) (i w : PrimeTriple) (X : ℕ) : Prop where
  local_gt : 1 < geoLocalScale ρ i
  local_hi : geoLocalScale ρ i ≤ X+2
  relative : |log (geoLocalScale ρ i : ℝ)/log (X:ℝ)-1| ≤ ε/4
  product_lo : (geoLocalScale ρ i : ℝ)/3 ≤ (geoLow ρ i.1 : ℝ)*longLow ρ i.2.1 i.2.2
  product_hi : (geoLow ρ i.1 : ℝ)*longLow ρ i.2.1 i.2.2 ≤ 2*(geoLocalScale ρ i : ℝ)
  short_le : geoLow ρ i.1 ≤ geoHigh ρ i.1
  short_end : geoHigh ρ i.1 ≤ 2*geoLow ρ i.1
  long_end : geoLong ρ i ⊆ Icc (longLow ρ i.2.1 i.2.2) (2*longLow ρ i.2.1 i.2.2)
  short_pow : (geoLocalScale ρ i : ℝ)^(exponent (geoLocalScale ρ i) (geoLow ρ i.1)) = geoLow ρ i.1
  short_close : |exponent (geoLocalScale ρ i) (geoLow ρ i.1)-exponent X w.1| ≤ ε

private theorem pow_le_of_exponent {X n : ℕ} {a : ℝ} (hX : 1 < (X:ℝ)) (hn : 0 < n)
    (ha : a ≤ exponent X n) : (X:ℝ)^a ≤ n := by
  unfold exponent at ha
  have hpos := zero_lt_one.trans hX
  rw [rpow_def_of_pos hpos, ← exp_log (show (0:ℝ) < n by exact_mod_cast hn)]
  exact exp_le_exp.mpr (by simpa only [mul_comm] using (le_div_iff₀ (log_pos hX)).mp ha)

theorem geo_local_bounds_eventually {ρ ε : ℝ} (hρ : 1 < ρ) (hρ' : ρ ≤ 101/100)
    (hε : 0 < ε) (hε' : ε ≤ 1/1000) :
    ∀ᶠ X : ℕ in atTop, ∀ (i w : PrimeTriple),
      w ∈ geoBox ρ i → InWindow X 0 w →
      1/4 ≤ exponent X w.1 → 1/4 ≤ exponent X w.2.1 → 1/4 ≤ exponent X w.2.2 →
      GeoLocalBounds ρ ε i w X := by
  have hd : 0 < ε/4 := by positivity
  have hbig := (tendsto_rpow_atTop (show 0 < (1/4:ℝ) by norm_num)).eventually
    (eventually_ge_atTop (202:ℝ))
  filter_upwards [eventually_gt_atTop (1:ℕ), tendsto_natCast_atTop_atTop.eventually hbig,
    log_nat_tendsto.eventually (eventually_ge_atTop (4*log 2/ε)),cutoff_log_uniform hρ hd]
    with X hX hbig hlogBig huniform
  intro i w hw hwin ha hb hc
  have hX' : 1 < (X:ℝ) := by exact_mod_cast hX
  have hlX := log_pos hX'
  have hρ₀ := zero_lt_one.trans hρ
  obtain ⟨hp,h₁,h₂,h₃⟩ := geoBox_factor_range hρ hw
  have hbig' (j p : ℕ) (hp : 0 < p) (h : (1/4:ℝ) ≤ exponent X p)
      (hj : (p:ℝ) < ρ*geoBase ρ j) : 100 ≤ geoBase ρ j := by
    have hlow := hbig.trans (pow_le_of_exponent hX' hp h)
    have hbase : 0 ≤ geoBase ρ j := by unfold geoBase; positivity
    have hupper := mul_le_mul_of_nonneg_right hρ' hbase
    linarith
  obtain ⟨haMem,hbcMem⟩ := mem_product.mp hw
  obtain ⟨hbMem,hcMem⟩ := mem_product.mp hbcMem
  have hap := hp _ haMem
  have hbp := ((mem_geoPrimes hρ).mp hbMem).1
  have hcp := ((mem_geoPrimes hρ).mp hcMem).1
  have hA := hbig' _ _ hap.pos ha h₁.2
  have hB := hbig' _ _ hbp.pos hb h₂.2
  have hC := hbig' _ _ hcp.pos hc h₃.2
  have hBC : 100 ≤ geoBase ρ i.2.1 * geoBase ρ i.2.2 := by
    have h := mul_le_mul hB hC (by norm_num) (by linarith)
    linarith
  obtain ⟨hn,hn',hnv,hv⟩ := geo_mesh_bounds hρ hρ' hA
  obtain ⟨hm,hm',hJ⟩ := longLow_bounds hρ hρ' hBC
  let Y := geoLocalScale ρ i
  have hYe : Y = ⌈geoBase ρ i.1 * (geoBase ρ i.2.1 * geoBase ρ i.2.2)⌉₊ := rfl
  have ⟨hYlo,hYhi⟩ : cutoff X/ρ^3 ≤ (Y:ℝ) ∧ (Y:ℝ) ≤ X+2 := by
    have hpWin : (X:ℝ)/(log (X:ℝ))^5 < (w.1:ℝ)*w.2.1*w.2.2 := by
      simpa only [cutoff, tripleProduct, Nat.cast_mul] using hwin.2.2
    have hpHi : (w.1:ℝ)*w.2.1*w.2.2 ≤ X+2 := by
      exact_mod_cast hwin.2.1
    have h := mesh_product_scale hρ (by linarith : 0 < geoBase ρ i.2.1)
      (by linarith : 0 < geoBase ρ i.2.2) h₁.1 h₂.1 h₃.1 h₁.2 h₂.2 h₃.2 hpWin hpHi
    simpa only [hYe, cutoff, mul_assoc] using h
  have hWinHi : (Y:ℝ) ≤ windowUpper ρ X := by
    unfold windowUpper
    exact hYhi.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hρ.le))
  obtain ⟨hYpos,hrel⟩ := huniform Y hYlo hWinHi
  have hhl : log (X:ℝ)/2 ≤ log (Y:ℝ) := by
    have hrat := (abs_le.mp hrel).1
    have hle : (1/2:ℝ) ≤ log (Y:ℝ)/log (X:ℝ) := by linarith
    have hh := (le_div_iff₀ hlX).mp hle
    linarith
  have hY : 1 < (Y:ℝ) := by
    exact (log_pos_iff hYpos.le).mp (lt_of_lt_of_le (by positivity) hhl)
  have hlY := log_pos hY
  have hlog2 : log 2 / log (Y:ℝ) ≤ ε/2 := by
    apply (div_le_iff₀ hlY).mpr
    have hb := (div_le_iff₀ hε).mp hlogBig
    nlinarith only [hb,mul_le_mul_of_nonneg_right hhl hε.le]
  let N := geoLow ρ i.1
  have hN : 0 < N := by
    exact Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le (by linarith : (0:ℝ) < (99/100:ℝ)*geoBase ρ i.1) hn)
  have hNw : N ≤ w.1 ∧ w.1 ≤ 2*N := by
    rw [geoPrimes_eq hρ] at haMem
    obtain ⟨h₀,hV⟩ := mem_Ioc.mp (mem_filter.mp haMem).1
    exact ⟨h₀.le,hV.trans hv⟩
  have hlogNear : |exponent Y N-exponent Y w.1| ≤ ε/2 := by
    have hN₀ : (0:ℝ) < N := by exact_mod_cast hN
    have hw₀ : (0:ℝ) < w.1 := by exact_mod_cast hap.pos
    have hle := log_le_log hN₀ (show (N:ℝ) ≤ w.1 by exact_mod_cast hNw.1)
    have hhi := log_le_log hw₀ (show (w.1:ℝ) ≤ 2*(N:ℝ) by exact_mod_cast hNw.2)
    rw [log_mul two_ne_zero hN₀.ne'] at hhi
    unfold exponent
    rw [← sub_div, abs_div,abs_of_pos hlY,abs_of_nonpos (sub_nonpos.mpr hle)]
    exact (div_le_div_of_nonneg_right (by linarith) hlY.le).trans hlog2
  have hwX : w.1 ≤ X := by
    have hfour : (4:ℝ) ≤ (w.2.1:ℝ)*w.2.2 := by
      calc
        _ = (2:ℝ)*2 := by norm_num
        _ ≤ _ := mul_le_mul (by exact_mod_cast hbp.two_le) (by exact_mod_cast hcp.two_le)
          (by norm_num) (by positivity)
    have hprod := mul_le_mul_of_nonneg_left hfour (Nat.cast_nonneg w.1)
    have hwin' : (w.1:ℝ)*w.2.1*w.2.2 ≤ X+2 := by exact_mod_cast hwin.2.1
    exact_mod_cast (show (w.1:ℝ) ≤ X by nlinarith only [hprod,hwin',hX'])
  have hExp := exponent_change hX' hY (show 0 ≤ ε/2 by positivity)
    (show ε/2 ≤ 1 by linarith) hwX hap.pos (by
      convert hrel using 1
      ring)
  have hEq : (Y:ℝ)^(exponent Y N) = N := by
    unfold exponent
    rw [rpow_def_of_pos hYpos,mul_div_cancel₀ _ hlY.ne',exp_log]
    exact Nat.cast_pos.mpr hN
  obtain ⟨hNM₁,hNM₂⟩ := mesh_nm hA hBC hn hn' hm hm' hYe
  refine ⟨by exact_mod_cast hY,by exact_mod_cast hYhi,hrel,hNM₁,hNM₂,hnv,hv,hJ,hEq,?_⟩
  calc
    _ ≤ |exponent Y N-exponent Y w.1| + |exponent Y w.1-exponent X w.1| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (exponent Y N-exponent Y w.1)
        (exponent Y w.1-exponent X w.1)
    _ ≤ ε/2+ε/2 := add_le_add hlogNear (by simpa only [abs_sub_comm] using hExp)
    _ = ε := by ring

end ChenTriangle

end PartSieveCellScale

section PartSieveCellError

open Filter Real ChenSwitch

namespace ChenTriangle

theorem local_log_comparison {X Y : ℕ} (hX : 1 < (X:ℝ))
    (hNear : |log (Y:ℝ)/log (X:ℝ)-1| ≤ 1/2) :
    log (X:ℝ)/2 ≤ log (Y:ℝ) ∧ log (Y:ℝ) ≤ 2*log (X:ℝ) := by
  have hL := log_pos hX
  obtain ⟨hl,hu⟩ := abs_le.mp hNear
  have h₁ := (le_div_iff₀ hL).mp (show (1/2:ℝ) ≤ log (Y:ℝ)/log (X:ℝ) by linarith)
  have h₂ := (div_le_iff₀ hL).mp (show log (Y:ℝ)/log (X:ℝ) ≤ 2 by linarith)
  exact ⟨by linarith,h₂⟩

theorem eventually_large_local (D : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, 1 < Y → log (X:ℝ)/2 ≤ log (Y:ℝ) → D ≤ Y := by
  filter_upwards [log_nat_tendsto.eventually (eventually_ge_atTop (2*log ((D:ℝ)+2)))]
    with X hX
  intro Y hY hl
  have hp : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlog : log ((D:ℝ)+2) ≤ log (Y:ℝ) := by linarith
  have h := (log_le_log_iff (show 0 < (D:ℝ)+2 by positivity) hp).mp hlog
  exact_mod_cast (show (D:ℝ) ≤ Y by linarith)

theorem local_roughness {X Y : ℕ} {u : ℝ} (hX : 0 < (X:ℝ)) (hY : 0 < (Y:ℝ))
    (hu : 0 ≤ u) (h : log (Y:ℝ) ≤ 2*log (X:ℝ)) : (Y:ℝ)^(u/2) ≤ (X:ℝ)^u := by
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ u/2 by positivity)
  rw [rpow_def_of_pos hX,rpow_def_of_pos hY]
  exact exp_le_exp.mpr (by nlinarith only [hh])

theorem local_error_le {X Y : ℕ} {C : ℝ} (A : ℕ) (hX : 2 ≤ X) (hC : 0 ≤ C)
    (hY : Y ≤ X+2) (hl : log (X:ℝ)/2 ≤ log (Y:ℝ)) :
    C*(Y:ℝ)/(log (Y:ℝ))^A ≤ (C*2^(A+1))*(X:ℝ)/(log (X:ℝ))^A := by
  have hX' : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hL : 0 < log (X:ℝ) := log_pos (by linarith)
  have hY' : (Y:ℝ) ≤ 2*(X:ℝ) := by
    have h : (Y:ℝ) ≤ X+2 := by exact_mod_cast hY
    linarith
  calc
    _ ≤ C*(2*(X:ℝ))/(log (X:ℝ)/2)^A := by
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hY' hC) (by positivity)
        (pow_le_pow_left₀ (by positivity) hl A)
    _ = _ := by
      rw [div_pow,pow_succ]
      field_simp

theorem eventually_box_error_budget (L : ℕ) (C K : ℝ) :
    ∀ᶠ X : ℕ in atTop, (C*(log (X:ℝ))^L)*(K*X/(log (X:ℝ))^(L+9)) ≤
      (X:ℝ)/(log (X:ℝ))^7 := by
  filter_upwards [log_nat_tendsto.eventually (eventually_ge_atTop (max 1 (C*K)))] with X h
  have hL : 1 ≤ log (X:ℝ) := (le_max_left _ _).trans h
  have hL₀ := zero_lt_one.trans_le hL
  have hK : C*K ≤ (log (X:ℝ))^2 := by
    have hk := (le_max_right (1:ℝ) (C*K)).trans h
    nlinarith only [hk,hL,mul_nonneg (sub_nonneg.mpr hL) hL₀.le]
  calc
    _ = (C*K)*(X:ℝ)/(log (X:ℝ))^9 := by
      rw [pow_add]
      field_simp
    _ ≤ (log (X:ℝ))^2*(X:ℝ)/(log (X:ℝ))^9 := by gcongr
    _ = _ := by field_simp

end ChenTriangle

end PartSieveCellError

section PartSieveCellTest

open Filter Finset Real ChenSwitch
open scoped Classical

namespace ChenTriangle

/-- One global error for all three choices of short prime in a geometric cell. -/
def CellColumnTest (ρ margin u : ℝ) (B X : ℕ) (i w : PrimeTriple) (err : ℝ) : Prop :=
  ∀ (lane : Fin 3) {q r s : ℝ} {D₁ D₂ D₃ : ℕ},
    TripleShape margin (exponent X (shortLane lane w).1) q r s →
    (D₁:ℝ) ≤ 2*(X:ℝ)^q → (D₂:ℝ) ≤ 2*(X:ℝ)^r → (D₃:ℝ) ≤ 2*(X:ℝ)^s →
    ColumnTest (boxDisc (geoPrimes ρ (shortLane lane i).1) (geoLong ρ (shortLane lane i)))
      D₁ D₂ D₃ B ((X:ℝ)^u) err

theorem eventually_cellColumnTest (A B : ℕ) {ρ margin u : ℝ}
    (hρ : 1 < ρ) (hρ' : ρ ≤ 101/100) (hm₀ : 2/10^8 ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 < u) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ (cell : AngleCell) (i w : PrimeTriple),
      w ∈ geoBox ρ i → InWindow X 0 w → HasAngle cell X w →
      CellColumnTest ρ margin u B X i w (K*X/(log (X:ℝ))^A) := by
  have hm : 0 < margin := (by norm_num : (0:ℝ) < 2/10^8).trans_le hm₀
  let ε := min (margin/36) (1/1000)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε' : ε ≤ 1/1000 := min_le_right _ _
  have hεm : 18*ε ≤ margin/2 := by linarith [min_le_left (margin/36) (1/1000)]
  obtain ⟨C,hC,hdisp⟩ := eventually_columnTest A B (margin:=margin/2) (u:=u/2)
    (by linarith) (by linarith) (by positivity)
  obtain ⟨D,hD⟩ := eventually_atTop.mp hdisp
  refine ⟨C*2^(A+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ), geo_exponent_bounds hρ hε,
    geo_local_bounds_eventually hρ hρ' hε hε', eventually_large_local D]
    with X hX hexp hlocal hlarge
  intro cell i w hw hWin hAngle lane q r s D₁ D₂ D₃ hs h₁ h₂ h₃
  have hX' : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  let j := shortLane lane i
  let z := shortLane lane w
  let Y := geoLocalScale ρ j
  let N := geoLow ρ j.1
  let V := geoHigh ρ j.1
  let M := longLow ρ j.2.1 j.2.2
  let t := exponent X z.1
  let t' := exponent Y N
  have hz : z ∈ geoBox ρ j := shortLane_mem lane hw
  have hWin' : InWindow X 0 z := shortLane_inWindow lane hWin
  have hAngles := hexp cell i w w hw hWin hAngle hw
  have hzAngles :
      (2/7-ε ≤ t ∧ t ≤ 3/7+ε) ∧
      1/4 ≤ exponent X z.2.1 ∧ 1/4 ≤ exponent X z.2.2 := by
    dsimp only at hAngles
    dsimp only [t,z]
    fin_cases lane <;> simp only [shortLane]
    all_goals rcases hAngles with ⟨⟨h₁,h₁'⟩,⟨h₂,h₂'⟩,⟨h₃,h₃'⟩⟩
    all_goals refine ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have hscale := hlocal j z hz hWin' (by linarith [hzAngles.1.1]) hzAngles.2.1 hzAngles.2.2
  have hY : 1 < (Y:ℝ) := by exact_mod_cast hscale.local_gt
  have hrel : |log (Y:ℝ)/log (X:ℝ)-1| ≤ ε/4 := hscale.relative
  have hlogs := local_log_comparison hX' (hrel.trans (by linarith))
  have hD' := hlarge Y hscale.local_gt hlogs.1
  have ht : 2/7-ε ≤ t ∧ t ≤ 3/7+ε := hzAngles.1
  have htClose : |t'-t| ≤ ε := hscale.short_close
  have htBounds := abs_le.mp htClose
  have ht'₀ : 28/100 ≤ t' := by linarith [ht.1, htBounds.1]
  have ht'₁ : t' ≤ 44/100 := by linarith [ht.2, htBounds.2]
  have hs' : TripleShape (margin/2) t' (q+ε) (r+ε) (s+ε) := by
    refine ⟨by linarith [hs.q_nonneg],by linarith [hs.r_nonneg],by linarith [hs.s_nonneg],?_,?_,?_⟩
    · linarith [hs.short,htBounds.1]
    · linarith [hs.diagonal,htBounds.2]
    · linarith [hs.offDiagonal,htBounds.2]
  have hele : ε ≤ 1 := by linarith
  have hpow (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
      (X:ℝ)^a ≤ (Y:ℝ)^(a+ε) :=
    power_rescale hX' hY ha ha' hε.le hele (hrel.trans (by linarith))
  have hq := hpow q hs.q_nonneg (by linarith [hs.short,ht.2])
  have hr := hpow r hs.r_nonneg (by linarith [hs.diagonal,hs.s_nonneg,ht.1])
  have hsr := hpow s hs.s_nonneg (by linarith [hs.diagonal,hs.r_nonneg,ht.1])
  have hpN : (Y:ℝ)^t' = N := hscale.short_pow
  have hNlo : (Y:ℝ)^t'/2 ≤ N := by rw [hpN]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hNhi : (N:ℝ) ≤ 2*(Y:ℝ)^t' := by rw [hpN]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hc := hD Y hD' ht'₀ ht'₁ hs' hNlo hNhi hscale.product_lo hscale.product_hi
    hscale.short_le hscale.short_end hscale.long_end
    (h₁.trans (by gcongr)) (h₂.trans (by gcongr)) (h₃.trans (by gcongr))
  have hrough := local_roughness (zero_lt_one.trans hX') (zero_lt_one.trans hY) hu.le hlogs.2
  change ColumnTest (boxDisc (geoPrimes ρ j.1) (geoLong ρ j)) D₁ D₂ D₃ B _ _
  rw [geoPrimes_eq hρ]
  intro a b c ha hb hc' hcond
  exact (hc a b c ha hb hc' (fun _ hv _ hw hh p hp hd => hrough.trans (hcond _ hv _ hw hh p hp hd))).trans
    (local_error_le A hX hC.le hscale.local_hi hlogs.1)

end ChenTriangle

end PartSieveCellTest

section PartSieveLane

open Finset ChenSwitch TwinSwitch.RChenDisp
open scoped Classical

namespace ChenTriangle

noncomputable section

private def undoLane (lane : Fin 3) (i : PrimeTriple) : PrimeTriple :=
  match lane.val with
  | 0 => i
  | 1 => (i.2.1,i.1,i.2.2)
  | _ => (i.2.1,i.2.2,i.1)

private theorem undo_apply (lane : Fin 3) (w : PrimeTriple) :
    undoLane lane (shortLane lane w) = w := by
  fin_cases lane <;> rfl

private theorem apply_undo (lane : Fin 3) (w : PrimeTriple) :
    shortLane lane (undoLane lane w) = w := by
  fin_cases lane <;> rfl

private theorem undo_mem {ρ : ℝ} {i w : PrimeTriple} (lane : Fin 3)
    (h : w ∈ geoBox ρ (shortLane lane i)) : undoLane lane w ∈ geoBox ρ i := by
  fin_cases lane <;> simp only [undoLane,shortLane,geoBox,mem_product] at h ⊢
  all_goals tauto

private theorem undo_product (lane : Fin 3) (w : PrimeTriple) :
    tripleProduct (undoLane lane w) = tripleProduct w := by
  have h := shortLane_product lane (undoLane lane w)
  rw [apply_undo] at h
  exact h.symm

theorem lane_trip_card (lane : Fin 3) (ρ : ℝ) (i : PrimeTriple)
    (f : ℕ → Prop) [DecidablePred f] :
    ((geoBox ρ (shortLane lane i)).filter (fun z => f (tripleProduct z))).card =
      ((geoBox ρ i).filter (fun z => f (tripleProduct z))).card := by
  symm
  refine card_bij (fun z _ => shortLane lane z) ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨shortLane_mem lane (mem_filter.mp hz).1,
      by rw [shortLane_product]; exact (mem_filter.mp hz).2⟩
  · intro a _ b _ h
    simpa only [undo_apply] using congrArg (undoLane lane) h
  · intro z hz
    have hmem := undo_mem lane (mem_filter.mp hz).1
    exact ⟨undoLane lane z,mem_filter.mpr ⟨hmem,
      by rw [undo_product]; exact (mem_filter.mp hz).2⟩,apply_undo lane z⟩

theorem geo_rect_card {ρ : ℝ} {i : PrimeTriple} (hρ : 1 < ρ) (hne : i.2.1 ≠ i.2.2)
    (f : ℕ → Prop) [DecidablePred f] :
    ((geoPrimes ρ i.1 ×ˢ geoLong ρ i).filter (fun z => f (z.1*z.2))).card =
      ((geoBox ρ i).filter (fun z => f (tripleProduct z))).card := by
  have hd : Disjoint (geoPrimes ρ i.2.1) (geoPrimes ρ i.2.2) := by
    rw [disjoint_left]
    exact fun p hp hq => hne (((mem_geoPrimes hρ).mp hp).2.symm.trans ((mem_geoPrimes hρ).mp hq).2)
  have hinj := prime_product_injective
    (fun _ hp => ((mem_geoPrimes hρ).mp hp).1)
    (fun _ hp => ((mem_geoPrimes hρ).mp hp).1) hd
  symm
  refine card_bij (fun z _ => (z.1,z.2.1*z.2.2)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hm,hf⟩ := mem_filter.mp hz
    obtain ⟨ha,hbc⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_image.mpr ⟨z.2,hbc,rfl⟩⟩,
      by simpa only [tripleProduct,mul_assoc] using hf⟩
  · intro a ha b hb h
    have he := congrArg Prod.fst h
    exact Prod.ext he
      (hinj (mem_product.mp (mem_filter.mp ha).1).2
        (mem_product.mp (mem_filter.mp hb).1).2 (congrArg Prod.snd h))
  · rintro ⟨a,d⟩ hz
    obtain ⟨hm,hf⟩ := mem_filter.mp hz
    obtain ⟨ha,hbc⟩ := mem_product.mp hm
    obtain ⟨⟨b,c⟩,hpair,he⟩ := mem_image.mp hbc
    change b*c = d at he
    subst d
    exact ⟨(a,b,c),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hpair⟩,
      by simpa only [tripleProduct,mul_assoc] using hf⟩,rfl⟩

theorem boxAllowed_geo {ρ : ℝ} {i w : PrimeTriple} (hw : w ∈ geoBox ρ i) (d : ℕ) :
    boxAllowed (geoPrimes ρ i.1 ∪ geoLong ρ i) d ↔
      ∀ z ∈ geoBox ρ i, Nat.Coprime (tripleProduct z) d := by
  obtain ⟨hw₁,hw₂⟩ := mem_product.mp hw
  constructor
  · intro h z hz
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
    rw [tripleProduct,mul_assoc]
    exact Nat.coprime_mul_iff_left.mpr ⟨h _ (mem_union_left _ hz₁),
      h _ (mem_union_right _ (mem_image.mpr ⟨z.2,hz₂,rfl⟩))⟩
  · intro h m hm
    rcases mem_union.mp hm with hm|hm
    · have hh := h (m,w.2) (mem_product.mpr ⟨hm,hw₂⟩)
      rw [tripleProduct,mul_assoc] at hh
      exact (Nat.coprime_mul_iff_left.mp hh).1
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
      have hh := h (w.1,z) (mem_product.mpr ⟨hw₁,hz⟩)
      rw [tripleProduct,mul_assoc] at hh
      exact (Nat.coprime_mul_iff_left.mp hh).2

theorem boxDisc_lane {ρ : ℝ} {i w : PrimeTriple} (lane : Fin 3)
    (hρ : 1 < ρ) (hw : w ∈ geoBox ρ i) (h₁ : i.1 < i.2.1) (h₂ : i.2.1 < i.2.2) :
    boxDisc (geoPrimes ρ (shortLane lane i).1) (geoLong ρ (shortLane lane i)) =
      boxDisc (geoPrimes ρ i.1) (geoLong ρ i) := by
  funext d
  let j := shortLane lane i
  have he : boxAllowed (geoPrimes ρ j.1 ∪ geoLong ρ j) d ↔
      boxAllowed (geoPrimes ρ i.1 ∪ geoLong ρ i) d := by
    rw [boxAllowed_geo (shortLane_mem lane hw),boxAllowed_geo hw]
    constructor
    · exact fun h z hz => by simpa only [shortLane_product] using h _ (shortLane_mem lane hz)
    · intro h z hz
      have hh := undo_mem lane hz
      simpa only [undo_product] using h _ hh
  have hf (f : ℕ → Prop) [DecidablePred f] :
      ((geoPrimes ρ j.1 ×ˢ geoLong ρ j).filter (fun z => f (z.1*z.2))).card =
        ((geoPrimes ρ i.1 ×ˢ geoLong ρ i).filter (fun z => f (z.1*z.2))).card :=
    (geo_rect_card hρ (shortLane_long_ne lane h₁ h₂) f).trans
      ((lane_trip_card lane ρ i f).trans (geo_rect_card hρ h₂.ne f).symm)
  unfold boxDisc discPrimeRect
  rw [if_congr he (by rw [hf (fun m => m % d = 2 % d), hf (fun m => Nat.Coprime m d)]) rfl]

end

end ChenTriangle

end PartSieveLane

section PartSieveCellCapacity

open Finset Real ChenSwitch
open scoped Classical

namespace ChenTriangle

private theorem exponent_pos_nat {X p : ℕ} (hX : 1 < (X:ℝ)) (hp : 0 < p) :
    0 ≤ exponent X p := by
  exact div_nonneg (log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp)) (log_pos hX).le

private theorem rpow_sum_exponent {n X : ℕ} (hX : 1 < (X:ℝ)) {x : Fin n → ℕ}
    (hx : ∀ j, 0 < x j) (L : Finset (Fin n)) :
    (X:ℝ)^(∑ j ∈ L, exponent X (x j)) = (∏ j ∈ L, x j : ℕ) := by
  have hX₀ := zero_lt_one.trans hX
  have hLog := log_pos hX
  induction L using Finset.induction_on with
  | empty => simp
  | @insert j L hj ih =>
    rw [sum_insert hj,prod_insert hj,Nat.cast_mul,Real.rpow_add hX₀,ih]
    congr 1
    rw [exponent,Real.rpow_def_of_pos hX₀,mul_div_cancel₀ _ hLog.ne',exp_log]
    exact Nat.cast_pos.mpr (hx j)

theorem SieveColumns.tupleCapacity {ρ margin δ u ε err : ℝ} {X U B n : ℕ}
    {i w : PrimeTriple} {x : Fin n → ℕ} {L R S : Finset (Fin n)}
    (lane : Fin 3) (hX : 1 < (X:ℝ)) (hρ : 1 < ρ) (hw : w ∈ geoBox ρ i)
    (hi₁ : i.1 < i.2.1) (hi₂ : i.2.1 < i.2.2)
    (htest : CellColumnTest ρ margin u B X i w err)
    (hx : ∀ j, 0 < x j) (hε : 0 ≤ ε) (hmargin : margin+8*ε ≤ δ)
    (hU : (U:ℝ) ≤ (X:ℝ)^(ε/2)) (h₂ : (2:ℝ)^n ≤ (X:ℝ)^(ε/2))
    (hUnion : L ∪ (R ∪ S) = univ)
    (hDisjoint : Disjoint L (R ∪ S)) (hRS : Disjoint R S)
    (h : SieveColumns δ (exponent X (shortLane lane w).1)
      (∑ j ∈ L, exponent X (x j)) (∑ j ∈ R, exponent X (x j)) (∑ j ∈ S, exponent X (x j))) :
    TupleCapacity (boxDisc (geoPrimes ρ i.1) (geoLong ρ i)) U B ((X:ℝ)^u) err x := by
  let q := ∑ j ∈ L, exponent X (x j)
  let r := ∑ j ∈ S, exponent X (x j)
  let s := ∑ j ∈ R, exponent X (x j)
  let t := exponent X (shortLane lane w).1
  let D₁ := U*2^n*∏ j ∈ L, x j
  let D₂ := 2^n*∏ j ∈ S, x j
  let D₃ := 2^n*∏ j ∈ R, x j
  have hp (a : Finset (Fin n)) : 0 ≤ ∑ j ∈ a, exponent X (x j) :=
    sum_nonneg fun j _ => exponent_pos_nat hX (hx j)
  have hcol : SieveColumns δ t q s r := h
  have hshape := hcol.toShape (hp L) (hp R) (hp S)
  have hfull : TripleShape margin t (q+ε) (r+ε) (s+ε) :=
    ⟨by linarith [hshape.q_nonneg],by linarith [hshape.r_nonneg],by linarith [hshape.s_nonneg],
      by linarith [hshape.short],by linarith [hshape.diagonal],by linarith [hshape.offDiagonal]⟩
  have hX₀ := zero_lt_one.trans hX
  have hU' : (U:ℝ)*2^n ≤ (X:ℝ)^ε := by
    calc
      _ ≤ (X:ℝ)^(ε/2)*(X:ℝ)^(ε/2) := mul_le_mul hU h₂ (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hX₀]; congr 1; ring
  have h₂' := h₂.trans (Real.rpow_le_rpow_of_exponent_le hX.le (show ε/2 ≤ ε by linarith))
  have hD₁ : (D₁:ℝ) ≤ 2*(X:ℝ)^(q+ε) := by
    dsimp only [D₁]
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← rpow_sum_exponent hX hx L,
      Real.rpow_add hX₀]
    change (U:ℝ)*2^n*(X:ℝ)^q ≤ 2*((X:ℝ)^q*(X:ℝ)^ε)
    calc
      _ ≤ (X:ℝ)^ε*(X:ℝ)^q := mul_le_mul_of_nonneg_right hU' (by positivity)
      _ ≤ _ := by rw [mul_comm ((X:ℝ)^ε)]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hTail (A : Finset (Fin n)) :
      ((2^n * ∏ j ∈ A, x j : ℕ):ℝ) ≤ 2*(X:ℝ)^((∑ j ∈ A, exponent X (x j))+ε) := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← rpow_sum_exponent hX hx A,Real.rpow_add hX₀]
    calc
      _ ≤ (X:ℝ)^ε*(X:ℝ)^(∑ j ∈ A, exponent X (x j)) :=
        mul_le_mul_of_nonneg_right h₂' (by positivity)
      _ ≤ _ := by rw [mul_comm ((X:ℝ)^ε)]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have htest' := htest lane hfull hD₁ (hTail S) (hTail R)
  rw [boxDisc_lane lane hρ hw hi₁ hi₂] at htest'
  refine ⟨L,S,R,D₁,D₂,D₃,?_,?_,hRS.symm,le_rfl,le_rfl,le_rfl,htest'⟩
  · simpa only [union_comm S R] using hUnion
  · simpa only [union_comm S R] using hDisjoint

end ChenTriangle

end PartSieveCellCapacity
