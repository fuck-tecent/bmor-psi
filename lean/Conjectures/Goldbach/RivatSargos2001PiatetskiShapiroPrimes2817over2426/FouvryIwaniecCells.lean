import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FouvryIwaniecMiddle
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankCellCancellation

namespace RivatSargos2001
noncomputable section
open Finset Real
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)

def fiWindow (γ : ℝ) (M N h lo hi : ℕ) (a b : ℕ → ℂ) :=
  ∑ m ∈ Ioc M (2*M),∑ n ∈ Ioc N (2*N),
    if lo < m*n ∧ m*n ≤ hi then a m*b n*eK ((h:ℝ)*((m:ℝ)*(n:ℝ))^γ) else 0

private theorem fiWindow_swap (γ : ℝ) (M N h lo hi : ℕ) (a b : ℕ → ℂ) :
    fiWindow γ M N h lo hi a b = fiWindow γ N M h lo hi b a := by
  unfold fiWindow
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  rw [Nat.mul_comm m n,mul_comm (m:ℝ) (n:ℝ),mul_comm (a m) (b n)]

private theorem fiWindow_factor (γ : ℝ) (M N h lo hi : ℕ) (a b : ℕ → ℂ) :
    fiWindow γ M N h lo hi a b = ∑ n ∈ Ioc N (2*N),b n*(∑ m ∈ Ioc M (2*M),
      if lo < m*n ∧ m*n ≤ hi then a m*eK ((h:ℝ)*((m:ℝ)*(n:ℝ))^γ) else 0) := by
  unfold fiWindow
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  split_ifs <;> ring

theorem fi_middle_both {γ δ : ℝ} (hg : 0<γ) (hg1 : γ<1) (hδ : 0<δ)
    (hmargin : 100*δ≤20*γ-17) : ∃ C : ℝ, 0<C ∧ ∀ (M H N lo hi : ℕ),
    16 ≤ max M N → 1≤M → 1≤H → 1≤N →
    let x := (M:ℝ)*N
    (max M N:ℝ)≤x^(3*γ-2-16*δ) → (H:ℝ)≤x^(1-γ+δ) →
    ∀ a b : ℕ → ℂ, (∀ m ∈ Ioc M (2*M), ‖a m‖≤1) → (∀ n ∈ Ioc N (2*N), ‖b n‖≤1) →
    (∑ h ∈ Ico H (2*H), ‖fiWindow γ M N h lo hi a b‖) ≤ C*x^(1-δ) := by
  obtain ⟨C,hC,h⟩ := fi_middle_product hg hg1 hδ hmargin
  refine ⟨C,hC,?_⟩
  intro M H N lo hi hsize hM hH hN x hcut hfreq a b ha hb
  have hs : x^(1/2:ℝ) ≤ max (M:ℝ) N := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    exact ⟨(Nat.cast_nonneg M).trans (le_max_left ..),by
      dsimp [x]; rw [sq]
      exact mul_le_mul (le_max_left ..) (le_max_right ..) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (le_max_left ..))⟩
  rcases le_total N M with hNM | hMN
  · rw [max_eq_left hNM] at hsize
    rw [max_eq_left (by exact_mod_cast hNM : (N:ℝ)≤M)] at hs hcut
    simpa only [fiWindow_factor] using h M H N lo hi hsize hH hN hs hcut hfreq a b ha hb
  · rw [max_eq_right hMN] at hsize
    rw [max_eq_right (by exact_mod_cast hMN : (M:ℝ)≤N)] at hs hcut
    have he : (N:ℝ)*M=x := by dsimp [x]; ring
    have hh := h N H M lo hi hsize hH hM (he ▸ hs) (he ▸ hcut) (he ▸ hfreq) b a hb ha
    simp_rw [fiWindow_swap γ M N,fiWindow_factor,← he]
    exact hh

private def fiBounded (X : ℕ) (a : ℕ → ℂ) (m : ℕ) := if m ∈ Icc 1 X then a m else 0

private theorem fiBounded_unit (X : ℕ) (a : ℕ → ℂ) (ha : hbUnit X a) (m : ℕ) :
    ‖fiBounded X a m‖≤1 := by
  dsimp [fiBounded]
  split_ifs with hm
  · exact ha m hm
  · simp

private def fiFree (X e : ℕ) (w : Bool) (n : ℕ) := fiBounded X (hbFreeWeight e w) n / (1+Real.log (X+1):ℝ)

private theorem fiFree_unit (X e : ℕ) (w : Bool) (n : ℕ) : ‖fiFree X e w n‖≤1 := by
  have hl := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) X] : 1 ≤ (X:ℝ)+1)
  have hg : 0<1+Real.log (X+1) := by linarith
  rw [fiFree,norm_div,Complex.norm_real,Real.norm_of_nonneg hg.le,div_le_one hg]
  by_cases hn : n ∈ Icc 1 X
  · rw [fiBounded,ite_eq_left hn,hbFreeWeight]
    split_ifs
    · have hn₁ : 1≤(n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg hn₁)]
      have hle : (n:ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp hn).2
      linarith only [Real.log_le_log (by linarith : 0<(n:ℝ)) (by linarith : (n:ℝ) ≤ X+1)]
    · rw [norm_one]; linarith
    · rw [norm_zero]; linarith
  · rw [fiBounded,ite_eq_right hn,norm_zero]; linarith

/-- The left endpoint of the free dyadic interval belongs to the preceding
    right-closed block. Including both adjacent blocks treats it exactly. -/
theorem hb_cell_middle_split {γ : ℝ} {X r H M e j : ℕ} (he : e=j+1) (hM : 0<M)
    (hr : r≤X) (a : ℕ → ℂ) (logW : Bool) :
    hbCellNorm γ X r H M a (hbFreeWeight e logW) ≤
      (1+Real.log (X+1))*((∑ h ∈ Ico H (2*H),‖fiWindow γ M (2^j) h (X/2) r
        (fiBounded X a) (fiFree X e logW)‖)+(∑ h ∈ Ico H (2*H),‖fiWindow γ M (2^e) h (X/2) r
        (fiBounded X a) (fiFree X e logW)‖)) := by
  classical
  let P := (2:ℕ)^j
  let D := (2:ℕ)^e
  let G := 1+Real.log ((X:ℝ)+1)
  have hG : 0<G := by dsimp [G]; linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) X] : 1≤(X:ℝ)+1)]
  have hPD : 2*P=D := by simp [P,D,he,pow_succ']
  let B := fiFree X e logW
  let A := fiBounded X a
  let Y := fun (h m n : ℕ) => if X/2 < m*n ∧ m*n ≤ r then A m*B n*eK ((h:ℝ)*((m:ℝ)*(n:ℝ))^γ) else 0
  have hdec (h m : ℕ) (hm : m ∈ Ioc M (2*M)) : ∑ n ∈ Icc 1 X,
      (if m*n ∈ Ioc (X/2) r then a m*hbFreeWeight e logW n*circlePhase ((h:ℝ)*((m*n:ℕ):ℝ)^γ) else 0) =
      (G:ℂ)*((∑ n ∈ Ioc P (2*P),Y h m n)+(∑ n ∈ Ioc D (2*D),Y h m n)) := by
    let S := Ioc P (2*P) ∪ Ioc D (2*D)
    have hdis : Disjoint (Ioc P (2*P)) (Ioc D (2*D)) := disjoint_left.mpr (fun n hn hn' => by
      have h₁ := (mem_Ioc.mp hn).2; have h₂ := (mem_Ioc.mp hn').1; omega)
    rw [← sum_union hdis,mul_sum]
    let f := fun n => (G:ℂ)*Y h m n
    have hf (n : ℕ) (hn : n ∈ Icc 1 X) :
        (if m*n ∈ Ioc (X/2) r then a m*hbFreeWeight e logW n*circlePhase ((h:ℝ)*((m*n:ℕ):ℝ)^γ) else 0) = f n := by
      dsimp only [f,Y]
      simp only [mem_Ioc]
      split_ifs with hmn
      · have hmx : m≤X := (Nat.le_mul_of_pos_right _ (mem_Icc.mp hn).1).trans (hmn.2.trans hr)
        have hm₁ := (mem_Ioc.mp hm).1
        have ha : m ∈ Icc 1 X := mem_Icc.mpr ⟨by omega,hmx⟩
        dsimp only [A,B,fiBounded,fiFree]
        rw [ite_eq_left ha,ite_eq_left hn,Nat.cast_mul]
        rw [show circlePhase ((h:ℝ)*((m:ℝ)*(n:ℝ))^γ) = eK ((h:ℝ)*((m:ℝ)*(n:ℝ))^γ) by
          unfold circlePhase eK; rw [mul_comm Complex.I]]
        change _ = (G:ℂ)*(a m*(hbFreeWeight e logW n/(G:ℂ))*_)
        field_simp [show (G:ℂ)≠0 by exact_mod_cast hG.ne']
      · simp
    rw [sum_congr rfl hf]
    change ∑ n ∈ Icc 1 X, f n = ∑ n ∈ S, f n
    have hsupport (n : ℕ) (hf' : f n≠0) : n ∈ Icc 1 X ∧ n ∈ S := by
      have hBn : B n ≠ 0 := by
        intro hn
        exact hf' (by dsimp [f,Y]; simp [hn])
      have hI : n ∈ Icc 1 X := by
        by_contra hn
        exact hBn (by simp [B,fiFree,fiBounded,hn])
      have hlog : Nat.log 2 n=e := by
        by_contra hn
        exact hBn (by simp [B,fiFree,fiBounded,hI,hbFreeWeight,hn])
      have h₁ := Nat.pow_log_le_self 2 (show n≠0 by have := (mem_Icc.mp hI).1; omega)
      have h₂ := Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) n
      rw [hlog] at h₁ h₂
      rw [pow_succ'] at h₂
      have hP : 0<P := by dsimp [P]; positivity
      change D≤n at h₁
      change n<2*D at h₂
      refine ⟨hI,mem_union.mpr ?_⟩
      by_cases hDn : D=n
      · exact Or.inl (mem_Ioc.mpr ⟨by omega,by omega⟩)
      · exact Or.inr (mem_Ioc.mpr ⟨by omega,by omega⟩)
    apply sum_bij_ne_zero (fun n _ _ => n)
    · exact fun n _ hn => (hsupport n hn).2
    · exact fun _ _ _ _ _ _ h => h
    · exact fun n _ hn => ⟨n,(hsupport n hn).1,hn,rfl⟩
    · intros; rfl
  have hrow (h : ℕ) : hbCellSum γ X r M h a (hbFreeWeight e logW) =
      (G:ℂ)*(fiWindow γ M P h (X/2) r A B+fiWindow γ M D h (X/2) r A B) := by
    rw [hbCellSum,hbOuterInterval,ite_eq_right hM.ne']
    rw [sum_congr rfl (hdec h),← mul_sum,sum_add_distrib]
    rfl
  rw [hbCellNorm,mul_add,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro h _
  rw [hrow,norm_mul,Complex.norm_real,Real.norm_of_nonneg hG.le]
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) hG.le).trans_eq
  ring

private theorem fi_power_transfer {u v B W Y Z : ℝ} (hY : 1≤Y) (hZ : 0≤Z)
    (hu : 0≤u) (hu' : u≤1) (hB : 1≤B) (hz : Z≤B*Y) (hW : 0≤W)
    (hroom : W*B ≤ Y^(v-u)) :
    W*Z^u ≤ Y^v := by
  have hp := zero_lt_one.trans_le hY
  have h := Real.rpow_le_rpow hZ hz hu
  rw [Real.mul_rpow (by linarith) hp.le] at h
  have h' : B^u ≤ B := (Real.rpow_le_rpow_of_exponent_le hB hu').trans_eq (Real.rpow_one _)
  have ha := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right h' (by positivity))) hW
  apply ha.trans
  rw [← mul_assoc,show v=(v-u)+u by ring,Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right hroom (by positivity)

private theorem fi_cell_scales {γ α d X M D N H : ℝ} (hg : 2426/2817 < γ) (hg1 : γ≤9/10)
    (ha : 1/10≤α) (ha' : α≤1/6) (hd : d=(γ-31/36)/1000)
    (hY : 1≤M*N) (hX : 2≤X) (hM : 0<M) (hN : 0<N)
    (hsmall : N≤D) (hprod : M*D≤X) (hscale : X≤16*(M*N))
    (hroom : 1048576≤(M*N)^(d/2))
    (hfree : X^((1-α)/2)≤65536*D) (houter : (X/2)^(1-4*(1-γ)-20*d)≤M)
    (hfreq : H≤(X+1)^(1-γ+d/4)) :
    max M N ≤ (M*N)^(3*γ-2-16*d) ∧ H ≤ (M*N)^(1-γ+d) := by
  let y := M*N
  let p := 1-4*(1-γ)-20*d
  let β := 3*γ-2-16*d
  let u := (1-α)/2
  have hxp : 0<X := by linarith
  have hxhalf : 0<X/2 := by linarith
  have hu : 0≤u := by dsimp [u]; linarith
  have hu' : u≤1 := by dsimp [u]; linarith
  have hp : 0≤p := by dsimp [p]; linarith only [hd,hg,hg1]
  have hp' : p≤1 := by dsimp [p]; linarith only [hd,hg,hg1]
  have hdpos : 0<d := by linarith only [hd,hg]
  have room (v : ℝ) (hv : d/2≤v) : 1048576≤y^v :=
    hroom.trans (Real.rpow_le_rpow_of_exponent_le hY hv)
  have hleft : M≤65536*X^(1-u) := by
    rw [Real.rpow_sub hxp,Real.rpow_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hfree hM.le
    linarith only [h,mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ)≤65536)]
  have hright : N≤2*(X/2)^(1-p) := by
    rw [Real.rpow_sub hxhalf,Real.rpow_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left houter hN.le
    have h' := mul_le_mul_of_nonneg_left hsmall hM.le
    linarith only [h,h',hprod]
  have hMbound := fi_power_transfer (u:=1-u) (v:=β) (B:=16) (W:=65536) hY hxp.le
    (by linarith) (by linarith) (by norm_num) hscale (by norm_num)
    (by norm_num; apply room; dsimp [β,u]; linarith only [hd,hg,ha'])
  have hNbound := fi_power_transfer (u:=1-p) (v:=β) (B:=8) (W:=2) hY hxhalf.le
    (by linarith) (by linarith) (by norm_num) (by linarith only [hscale]) (by norm_num)
    (by apply (by norm_num : (2:ℝ)*8≤1048576).trans; apply room; dsimp [β,p]; linarith only [hg,hd])
  have hfreq' := fi_power_transfer (u:=1-γ+d/4) (v:=1-γ+d) (B:=17) (W:=1) hY
    (by linarith : 0≤X+1) (by linarith) (by linarith) (by norm_num) (by linarith only [hscale,hY]) (by norm_num)
    (by apply (by norm_num : (1:ℝ)*17≤1048576).trans; apply room; linarith)
  exact ⟨max_le (hleft.trans hMbound) (hright.trans hNbound),hfreq.trans (by simpa using hfreq')⟩

/-- In the larger-free-factor option of the rank decomposition, the
    complement of the long Type I estimate is covered by the fixed-shift
    estimate, including both possible orientations of the factors. -/
theorem hb_middle_free_cells {γ α : ℝ} (hg : 2426/2817 < γ) (hg1 : γ≤9/10)
    (ha : 1/10≤α) (ha' : α≤1/6) :
    let d := (γ-31/36)/1000
    ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ r ≤ X, ∀ H : ℕ, 1≤H →
    (H:ℝ)≤((X:ℝ)+1)^(1-γ+d/4) → ∀ e M : ℕ, (X:ℝ)^((1-α)/2)≤65536*(2:ℝ)^e →
    X < 8*(max 1 M)*2^e → max 1 M*2^e≤X →
    ((X:ℝ)/2)^(1-4*(1-γ)-20*d) < (max 1 M:ℝ) →
    ∀ a : ℕ → ℂ, hbUnit X a → ∀ w : Bool,
      hbCellNorm γ X r H M a (hbFreeWeight e w) ≤ C*((X:ℝ)+1)^(1-d/2) := by
  intro d
  have hd : 0<d := by dsimp [d]; linarith
  have hd' : d≤1 := by dsimp [d]; linarith
  obtain ⟨K,hK,h⟩ := fi_middle_both (by linarith : 0<γ) (by linarith : γ<1) hd
    (by dsimp [d]; linarith only [hg])
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp ((tendsto_rpow_atTop (half_pos hd)).eventually_ge_atTop (1048576:ℝ))
  refine ⟨(1+2/d)*(2*K),by positivity,⌈16*(max R 256)⌉₊,?_⟩
  intro X hX r hr H hH hfreq e M hfree hlo hhi hout a ha₀ w
  have hbig : 16*max R 256 ≤ (X:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hX)
  have hX' : 2≤(X:ℝ) := by linarith only [hbig,le_max_right R 256]
  have hXR : R≤(X:ℝ) := by linarith only [hbig,le_max_left R 256,le_max_right R 256]
  have hX₁ : 1≤(X:ℝ) := by linarith
  have hM : 1≤M := by
    by_contra! hm
    have hb := Real.one_le_rpow (by linarith : 1≤(X:ℝ)/2)
      (by dsimp [d]; linarith only [hg,hg1] : 0≤1-4*(1-γ)-20*d)
    rw [max_eq_left (by exact_mod_cast hm.le : (M:ℝ)≤1)] at hout
    linarith only [hb,hout]
  rw [max_eq_right hM] at hlo hhi
  rw [max_eq_right (by exact_mod_cast hM : (1:ℝ)≤M)] at hout
  have he : 0<e := by
    by_contra! he
    have he' : e=0 := by omega
    rw [he',pow_zero,mul_one] at hfree
    have hR' := hR (X:ℝ) hXR
    have h₁ := Real.rpow_le_rpow_of_exponent_le hX₁ (by dsimp [d]; linarith : d/2≤(1-α)/2)
    linarith only [h₁,hfree,hR']
  obtain ⟨j,hej⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let D := (2:ℕ)^e
  let P := (2:ℕ)^j
  have hPD : 2*P=D := by simp [P,D,hej,pow_succ']
  have hMD : (M:ℝ)*D≤X := by exact_mod_cast hhi
  have hMX : (X:ℝ)<8*M*D := by exact_mod_cast hlo
  let Z := (X:ℝ)+1
  have hZ : 1≤Z := by dsimp [Z]; linarith
  have hZp := zero_lt_one.trans_le hZ
  have hcell (N : ℕ) (hN : 0<N) (hN₁ : N≤D) (hN₂ : D≤2*N) :
      ∑ h ∈ Ico H (2*H),‖fiWindow γ M N h (X/2) r (fiBounded X a) (fiFree X e w)‖ ≤ K*Z^(1-d) := by
    let y := (M:ℝ)*N
    have hN₁r : (N:ℝ)≤D := by exact_mod_cast hN₁
    have hN₂r : (D:ℝ)≤2*N := by exact_mod_cast hN₂
    have hscale : (X:ℝ)≤16*y := by dsimp [y]; linarith only [hMX,mul_le_mul_of_nonneg_left hN₂r (Nat.cast_nonneg M)]
    have hyR : R≤y := by linarith only [hscale,hbig,le_max_left R 256]
    have hy256 : 256≤y := by linarith only [hscale,hbig,le_max_right R 256]
    have hy : 1≤y := by linarith only [hy256]
    have hsize : 16 ≤ max M N := by
      by_contra! hmax
      have hm := (le_max_left M N).trans_lt hmax
      have hn := (le_max_right M N).trans_lt hmax
      have hmn : M*N<16*16 := Nat.mul_lt_mul_of_lt_of_le hm hn.le (by omega)
      have h' : y<256 := by dsimp [y]; exact_mod_cast (show M*N<256 by omega)
      linarith only [h',hy256]
    have hs := fi_cell_scales hg hg1 ha ha' (show d=(γ-31/36)/1000 from rfl) hy hX'
      (by exact_mod_cast hM : 0<(M:ℝ))
      (by exact_mod_cast hN : 0<(N:ℝ)) hN₁r hMD hscale (hR y hyR) (by simpa only [D,Nat.cast_pow,Nat.cast_ofNat] using hfree) hout.le hfreq
    apply (h M H N (X/2) r hsize hM hH hN hs.1 hs.2 _ _
      (fun m _ => fiBounded_unit X a ha₀ m) (fun n _ => fiFree_unit X e w n)).trans
    have hyX := (mul_le_mul_of_nonneg_left hN₁r (Nat.cast_nonneg M)).trans hMD
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by dsimp [Z]; linarith only [hyX])
      (by linarith)) hK.le
  have hP := hcell P (by dsimp [P]; positivity) (by omega) hPD.ge
  have hD := hcell D (by dsimp [D]; positivity) (le_refl _) (by omega)
  apply (hb_cell_middle_split hej hM hr a w).trans
  have hlog : 1+Real.log Z ≤ (1+2/d)*Z^(d/2) := by
    have hh := Real.log_le_rpow_div hZp.le (half_pos hd)
    rw [show (1+2/d)*Z^(d/2)=Z^(d/2)+Z^(d/2)/(d/2) by ring]
    linarith only [hh,Real.one_le_rpow hZ (half_pos hd).le]
  have hall := mul_le_mul hlog (add_le_add hP hD)
    (add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)) (by positivity)
  apply hall.trans_eq
  change _ = (1+2/d)*(2*K)*Z^(1-d/2)
  rw [show 1-d/2=d/2+(1-d) by ring,Real.rpow_add hZp]
  ring

end
end RivatSargos2001
