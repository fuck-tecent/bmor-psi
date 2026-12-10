import Mathlib
import Conjectures.Goldbach.AlpogeWangDeterminantFiberBudget
open Finset
namespace LichtmanDet
private abbrev Tuple := ℕ × ((ℕ × ℕ) × (ℤ × ℤ))
private abbrev Key := ℕ × (ℕ × (ℤ × ℤ))
private def signed (N:ℕ) := (Icc (-(N:ℤ)) (N:ℤ)).erase 0
private lemma signed_card (N:ℕ) : (signed N).card = 2*N := by
  rw [signed,card_erase_of_mem (mem_Icc.mpr (by constructor <;> omega)),Int.card_Icc]
  omega
private lemma signed_iff (N:ℕ) (j:ℤ) : j ∈ signed N ↔ j ≠ 0 ∧ j.natAbs ≤ N := by
  simp only [signed,mem_erase,mem_Icc,←abs_le,←Int.natCast_natAbs,Int.ofNat_le]
private def det (t:Tuple) : ℤ := t.2.2.2*(t.2.1.1:ℤ)-t.2.2.1*(t.2.1.2:ℤ)
private def key (h:ℕ) (t:Tuple) : Key := (t.1,t.2.1.2,t.2.2.1,det t/h)
end LichtmanDet
open LichtmanDet
private theorem lichtmanDivisibleCount : (by
  classical
  exact
    ∀ (G U J h T : ℕ), 0 < G → 0 < U → 0 < h →
      (∀ m ∈ Finset.Icc 1 (4*J*U), m.divisors.card ≤ T) →
      let gShell := Finset.Ico G (2*G)
      let side := Finset.Ioc U (2*U)
      let freq := (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0
      let tuples := (gShell.product ((side.product side).product (freq.product freq))).filter
        (fun a =>
          let n := a.2.2.2 * (a.2.1.1 : ℤ) - a.2.2.1 * (a.2.1.2 : ℤ)
          n ≠ 0 ∧ h ∣ n.natAbs)
      (tuples.card : ℝ) ≤ 16 * (G : ℝ) * (J : ℝ)^2 * (U : ℝ)^2 * (T : ℝ) / (h : ℝ)) := by
  classical
  intro G U J h T hG hU hh hT shell side freq tuples
  let M := 4*J*U/h
  let target := shell.product (side.product (freq.product (signed M)))
  have basic {t:Tuple} (ht:t ∈ tuples) :
      t.1 ∈ shell ∧ t.2.1.1 ∈ side ∧ t.2.1.2 ∈ side ∧ t.2.2.1 ∈ signed J ∧ t.2.2.2 ∈ signed J ∧
      det t ≠ 0 ∧ h ∣ (det t).natAbs := by
    obtain ⟨ht,hn,hd⟩ := mem_filter.mp ht
    simp only [product_eq_sprod,mem_product] at ht
    exact ⟨ht.1,ht.2.1.1,ht.2.1.2,ht.2.2.1,ht.2.2.2,hn,hd⟩
  have divkey {t:Tuple} (ht:t ∈ tuples) : det t/h*(h:ℤ) = det t :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (basic ht).2.2.2.2.2.2)
  have maps : (tuples:Set Tuple).MapsTo (key h) target := by
    intro t ht
    obtain ⟨hs,h1,h2,h3,h4,hn,hdiv⟩ := basic ht
    have h3' := ((signed_iff _ _).mp h3).2
    have h4' := ((signed_iff _ _).mp h4).2
    have h1' := (mem_Ioc.mp h1).2
    have h2' := (mem_Ioc.mp h2).2
    have hab : (det t).natAbs ≤ 4*J*U := calc
      _ ≤ (t.2.2.2*(t.2.1.1:ℤ)).natAbs+(t.2.2.1*(t.2.1.2:ℤ)).natAbs := Int.natAbs_sub_le ..
      _ ≤ J*(2*U)+J*(2*U) := by simp only [Int.natAbs_mul,Int.natAbs_natCast]; gcongr
      _ = _ := by ring
    change (_,_,_,_) ∈ target
    apply mem_product.mpr
    refine ⟨hs,mem_product.mpr ⟨h2,mem_product.mpr ⟨h3,(signed_iff _ _).mpr ⟨?_,?_⟩⟩⟩⟩
    · intro hz
      change det t/(h:ℤ) = 0 at hz
      exact hn (by simpa only [hz,zero_mul] using (divkey ht).symm)
    · apply (Nat.le_div_iff_mul_le hh).mpr
      have he := congrArg Int.natAbs (divkey ht)
      simpa only [Int.natAbs_mul,Int.natAbs_natCast] using he.le.trans hab
  have fiber (b:Key) : (tuples.filter (key h · = b)).card ≤ T := by
    let F := tuples.filter (key h · = b)
    let Z := b.2.2.2*(h:ℤ)+b.2.2.1*(b.2.1:ℤ)
    have recov {t:Tuple} (ht:t ∈ F) :
        t.1=b.1 ∧ t.2.1.2=b.2.1 ∧ t.2.2.1=b.2.2.1 ∧ t.2.2.2*(t.2.1.1:ℤ)=Z := by
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      have h0 := congrArg Prod.fst he
      have h1 := congrArg (fun b:Key => b.2.1) he
      have h2 := congrArg (fun b:Key => b.2.2.1) he
      have h3 := congrArg (fun b:Key => b.2.2.2) he
      change det t/h = _ at h3
      refine ⟨h0,h1,h2,?_⟩
      dsimp only [Z]
      rw [←h1,←h2,←h3,divkey ht]
      dsimp only [key,det]
      ring
    by_cases hn:F.Nonempty
    · obtain ⟨t₀,h₀⟩ := hn
      obtain ⟨_,ha,_,_,hj,_,_⟩ := basic (mem_filter.mp h₀).1
      have hZ := congrArg Int.natAbs (recov h₀).2.2.2
      simp only [Int.natAbs_mul,Int.natAbs_natCast] at hZ
      have pos : 0 < Z.natAbs := by
        rw [←hZ]
        exact Nat.mul_pos (Int.natAbs_pos.mpr ((signed_iff _ _).mp hj).1) (hU.trans (mem_Ioc.mp ha).1)
      have ub : Z.natAbs ≤ 4*J*U := by
        rw [←hZ]
        exact (Nat.mul_le_mul ((signed_iff _ _).mp hj).2 (mem_Ioc.mp ha).2).trans (by nlinarith)
      apply le_trans _ (hT _ (mem_Icc.mpr ⟨pos,ub⟩))
      apply card_le_card_of_injOn (fun t:Tuple => t.2.1.1)
      · intro t ht
        have hval := congrArg Int.natAbs (recov ht).2.2.2
        simp only [Int.natAbs_mul,Int.natAbs_natCast] at hval
        exact Nat.mem_divisors.mpr ⟨⟨t.2.2.2.natAbs,by rw [←hval,Nat.mul_comm]⟩,pos.ne'⟩
      · intro x hx y hy he
        obtain ⟨x0,x1,x2,x3⟩ := recov hx
        obtain ⟨y0,y1,y2,y3⟩ := recov hy
        change x.2.1.1 = y.2.1.1 at he
        have hpos := hU.trans (mem_Ioc.mp (basic (mem_filter.mp hy).1).2.1).1
        have hz : x.2.2.2 = y.2.2.2 := by
          rw [he] at x3
          exact mul_right_cancel₀ (by exact_mod_cast hpos.ne' : (y.2.1.1:ℤ) ≠ 0) (x3.trans y3.symm)
        exact Prod.ext (x0.trans y0.symm) (Prod.ext (Prod.ext he (x1.trans y1.symm)) (Prod.ext (x2.trans y2.symm) hz))
    · change F.card ≤ T
      rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
      exact Nat.zero_le _
  have hcard : tuples.card ≤ target.card*T := by
    rw [card_eq_sum_card_fiberwise maps]
    simpa only [sum_const,smul_eq_mul,Nat.cast_id,nsmul_eq_mul] using (sum_le_sum (s:=target) (fun b _ => fiber b))
  have ecard : target.card = G * (U*(2*J*(2*M))) := by
    simp only [target,shell,side,show freq = signed J from rfl,product_eq_sprod,card_product,Nat.card_Ico,Nat.card_Ioc,signed_card]
    rw [show 2*G-G=G by omega,show 2*U-U=U by omega]
  rw [ecard] at hcard
  have hM := Nat.div_mul_le_self (4*J*U) h
  have hab : tuples.card*h ≤ 16*G*J^2*U^2*T := calc
    _ ≤ (G*(U*(2*J*(2*M)))*T)*h := Nat.mul_le_mul_right _ hcard
    _ = (4*G*U*J*T)*(M*h) := by ring
    _ ≤ (4*G*U*J*T)*(4*J*U) := Nat.mul_le_mul_left _ hM
    _ = _ := by ring
  exact (le_div_iff₀ (by exact_mod_cast hh : 0 < (h:ℝ))).mpr (by exact_mod_cast hab)
open Finset
theorem Conjectures.Goldbach.AlpogeWangLichtmanCompressedCoefficientEnergy : (by
  classical
  exact
    ∀ (G U J h T : ℕ) (B : ℝ)
        (a : ℕ × ((ℕ × ℕ) × (ℤ × ℤ)) → ℂ),
      0 < G → 0 < U → 0 < h → J ≤ G*U → 0 ≤ B →
      (∀ m ∈ Finset.Icc 1 (max (4*J*U) (8*G*U^2)), m.divisors.card ≤ T) →
      (∀ t, ‖a t‖ ≤ B) →
      let gShell := Finset.Ico G (2*G)
      let side := Finset.Ioc U (2*U)
      let freq := (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0
      let tuples := (gShell.product ((side.product side).product (freq.product freq))).filter
        (fun t => Nat.Coprime t.2.1.1 t.2.1.2)
      let code := fun t : ℕ × ((ℕ × ℕ) × (ℤ × ℤ)) =>
        (t.1*t.2.1.1*t.2.1.2,
         t.2.2.2*(t.2.1.1 : ℤ)-t.2.2.1*(t.2.1.2 : ℤ))
      let rows := ((Finset.Icc 1 (8*G*U^2)).product
        (Finset.Icc (-(4*(J : ℤ)*(U : ℤ))) (4*(J : ℤ)*(U : ℤ)))).filter
          (fun p => p.2 ≠ 0 ∧ h ∣ p.2.natAbs)
      (∑ p ∈ rows, ‖∑ t ∈ tuples.filter (fun t => code t = p), a t‖^2) ≤
        48 * (J : ℝ)^2 * ((G*U : ℕ) : ℝ)^2 * (T : ℝ)^3 * B^2 / (h : ℝ)) := by
  classical
  intro G U J h T B a hG hU hh hJ hB hT ha gs side freq tuples code rows
  let box := gs.product ((side.product side).product (freq.product freq))
  let raw := box.filter (fun t => (code t).2 ≠ 0 ∧ h ∣ (code t).2.natAbs)
  let row (p:ℕ × ℤ) := tuples.filter (fun t => code t = p)
  have count : (raw.card:ℝ) ≤ 16*(G:ℝ)*J^2*U^2*T/h :=
    lichtmanDivisibleCount G U J h T hG hU hh (fun m hm => hT _ (mem_Icc.mpr
      ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2.trans (le_max_left ..)⟩))
  have rowinfo {p:ℕ × ℤ} {t} (ht:t ∈ row p) :
      t ∈ box ∧ t.2.1.1.Coprime t.2.1.2 ∧ t.1*t.2.1.1*t.2.1.2=p.1 ∧
      t.2.2.2*(t.2.1.1:ℤ)-t.2.2.1*(t.2.1.2:ℤ)=p.2 := by
    obtain ⟨ht,eq⟩ := mem_filter.mp ht
    exact ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  have size {p:ℕ × ℤ} (hp:p ∈ rows) : (row p).card ≤ 3*G*T^2 := by
    have hq := mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1
    have hp0 : p.1 ≠ 0 := Nat.ne_of_gt hq.1
    let divs := p.1.divisors.product p.1.divisors
    have maps {t} (ht:t ∈ row p) : t.2.1 ∈ divs := by
      have e := (rowinfo ht).2.2.1
      apply mem_product.mpr
      constructor <;> apply Nat.mem_divisors.mpr <;> refine ⟨?_,hp0⟩
      · exact ⟨t.1*t.2.1.2,by rw [←e]; ring⟩
      · exact ⟨t.1*t.2.1.1,by rw [←e]; ring⟩
    have hbound (q:ℕ × ℕ) : ((row p).filter (fun t => t.2.1=q)).card ≤ 3*G := by
      let F := (row p).filter (fun t => t.2.1=q)
      by_cases hn:F.Nonempty
      · obtain ⟨t₀,ht₀⟩ := hn
        obtain ⟨ht₀,hq₀⟩ := mem_filter.mp ht₀
        obtain ⟨hbox,hcop,_,_⟩ := rowinfo ht₀
        have hsides := (mem_product.mp (mem_product.mp hbox).2).1
        rw [hq₀] at hsides
        have hx := (mem_Ioc.mp (mem_product.mp hsides).1).1
        have hy := (mem_Ioc.mp (mem_product.mp hsides).2).1
        rw [hq₀] at hcop
        let ints := Icc (-(J:ℤ)) (J:ℤ)
        let fiber := (ints.product ints).filter (fun z => z.1*(q.1:ℤ)-z.2*(q.2:ℤ)=p.2)
        have cf := Conjectures.Goldbach.AlpogeWangDeterminantFiberBudget q.2 q.1 J (hU.trans hy) (hU.trans hx) p.2
        change fiber.card ≤ _ at cf
        rw [show Nat.gcd q.2 q.1 = 1 from hcop.symm,mul_one] at cf
        have hm : U ≤ max q.2 q.1 := hy.le.trans (le_max_left ..)
        have upper : 2*J / max q.2 q.1 ≤ 2*G := by
          refine Nat.le_of_mul_le_mul_right ?_ (hU.trans_le hm)
          calc
            _ ≤ 2*J := Nat.div_mul_le_self .. 
            _ ≤ 2*(G*U) := Nat.mul_le_mul_left _ hJ
            _ ≤ (2*G)*max q.2 q.1 := by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hm
        have inj : F.card ≤ fiber.card := by
          apply card_le_card_of_injOn (fun t:ℕ × ((ℕ × ℕ) × (ℤ × ℤ)) => t.2.2.swap)
          · intro t ht
            obtain ⟨ht,he⟩ := mem_filter.mp ht
            obtain ⟨hbox,_,_,hd⟩ := rowinfo ht
            have fs := mem_product.mp (mem_product.mp (mem_product.mp hbox).2).2
            rw [he] at hd
            exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_erase.mp fs.2).2,(mem_erase.mp fs.1).2⟩,hd⟩
          · intro t ht z hz e
            obtain ⟨ht,he⟩ := mem_filter.mp ht
            obtain ⟨hz,ze⟩ := mem_filter.mp hz
            have et := (rowinfo ht).2.2.1
            have ez := (rowinfo hz).2.2.1
            rw [he] at et
            rw [ze] at ez
            have eqg := Nat.eq_of_mul_eq_mul_right (hU.trans hy) (et.trans ez.symm)
            exact Prod.ext (Nat.eq_of_mul_eq_mul_right (hU.trans hx) eqg)
              (Prod.ext (he.trans ze.symm) (Prod.swap_injective e))
        exact inj.trans (cf.trans (by omega))
      · change F.card ≤ 3*G
        simp [not_nonempty_iff_eq_empty.mp hn]
    have c := card_le_mul_card_image_of_maps_to (fun t ht => maps ht) (3*G) (fun q _ => hbound q)
    have nd := hT p.1 (mem_Icc.mpr ⟨hq.1,hq.2.trans (le_max_right ..)⟩)
    refine c.trans ?_
    simp only [divs,product_eq_sprod,card_product,pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul nd nd)
  have sumcard : (∑ p ∈ rows,(row p).card) ≤ raw.card := by
    rw [show (∑ p ∈ rows,(row p).card) = (tuples.filter (fun t => code t ∈ rows)).card from
      sum_card_fiberwise_eq_card_filter tuples rows code]
    apply card_le_card
    intro t ht
    obtain ⟨ha,hb⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).2⟩
  let D := (3*G*T^2:ℕ)
  have rowBound {p:ℕ × ℤ} (hp:p ∈ rows) :
      ‖∑ t ∈ row p,a t‖^2 ≤ (row p).card * ((D:ℝ)*B^2) := by
    have hc : ((row p).card:ℝ) ≤ D := by exact_mod_cast size hp
    have abs : ‖∑ t ∈ row p,a t‖ ≤ (row p).card*B := calc
      _ ≤ ∑ t ∈ row p,‖a t‖ := norm_sum_le .. 
      _ ≤ ∑ _ ∈ row p,B := sum_le_sum fun t _ => ha t
      _ = _ := by simp
    calc
      _ ≤ ((row p).card*B)^2 := by gcongr
      _ = ((row p).card:ℝ) * (((row p).card:ℝ)*B^2) := by ring
      _ ≤ _ := by gcongr
  have c' : (∑ p ∈ rows,((row p).card:ℝ)) ≤ (raw.card:ℝ) := by exact_mod_cast sumcard
  calc
    _ ≤ ∑ p ∈ rows,(row p).card * ((D:ℝ)*B^2) := sum_le_sum fun _ hp => rowBound hp
    _ = (∑ p ∈ rows,((row p).card:ℝ)) * ((D:ℝ)*B^2) := (sum_mul ..).symm
    _ ≤ (16*(G:ℝ)*J^2*U^2*T/h) * ((D:ℝ)*B^2) := mul_le_mul_of_nonneg_right (c'.trans count) (by positivity)
    _ = _ := by dsimp only [D]; push_cast; ring