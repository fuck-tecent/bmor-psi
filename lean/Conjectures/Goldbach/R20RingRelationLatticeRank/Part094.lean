import Conjectures.Goldbach.R20RingRelationLatticeRank.Part000
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part093
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Data.Nat.Prime.Basic

section
namespace PrimeRelations.ShortAnchor

open Finset Real

private theorem log_four_small : Real.log 4 ≤ 7/5 := by
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  linarith [Real.log_two_lt_d9]

private theorem log_from_base {u b c : ℝ} (hb : 0<b) (hu : b≤u)
    (hc : 1≤c) (hlog : Real.log b≤c) : Real.log u ≤ c*(u/b) := by
  have up := hb.trans_le hu
  have ratio : 1≤u/b := (le_div_iff₀ hb).mpr (by linarith)
  have l := Real.log_le_sub_one_of_pos (div_pos up hb)
  rw [Real.log_div up.ne' hb.ne'] at l
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ratio)]

private theorem exp_comparison {b : ℝ} (k : ℕ) (h : b≤(27/10:ℝ)^k) (hb : 0<b) :
    Real.log b≤k := by
  apply (Real.log_le_iff_le_exp hb).mpr
  have e : (27/10:ℝ)≤Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have le := h.trans (pow_le_pow_left₀ (by norm_num) e k)
  simpa only [← Real.exp_nat_mul,mul_one] using le

theorem proper_power_mass {x : ℝ} (hx : 10^8 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 2*Real.sqrt x := by
  have x1 : 1≤x := by linarith
  have x0 : 0<x := by linarith
  let t := Real.sqrt x
  let w := Real.sqrt t
  have t10000 : (10000:ℝ)≤t := by
    apply (Real.le_sqrt (by norm_num) x0.le).mpr
    norm_num at hx ⊢; exact hx
  have t0 : 0<t := by linarith
  have w100 : (100:ℝ)≤w := by
    apply (Real.le_sqrt (by norm_num) t0.le).mpr
    norm_num; exact t10000
  have w0 : 0<w := by linarith
  have logw := log_from_base (b:=100) (c:=5) (by norm_num) w100 (by norm_num)
    (exp_comparison 5 (by norm_num) (by norm_num))
  have ws : w^2=t := Real.sq_sqrt t0.le
  have lt : Real.log t ≤ w/10 := by
    rw [← ws,Real.log_pow]; push_cast; linarith
  have psi2 : Chebyshev.psi t ≤ (8/5)*t := by
    have est := Chebyshev.psi_le (by linarith : 1≤t)
    change Chebyshev.psi t ≤ Real.log 4*t + 2*w*Real.log t at est
    nlinarith only [est,mul_le_mul_of_nonneg_right log_four_small t0.le,
      mul_le_mul_of_nonneg_left lt w0.le,ws]
  have sixth : 20 ≤ x^(1/6:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ)≠0) (Real.rpow_nonneg x0.le _)
    rw [← Real.rpow_mul_natCast x0.le]; norm_num; linarith
  have cub : 20*x^(1/3:ℝ)≤t := by
    have v := mul_le_mul_of_nonneg_right sixth (Real.rpow_nonneg x0.le (1/3:ℝ))
    rw [← Real.rpow_add x0,show (1/6:ℝ)+1/3=1/2 by norm_num,← Real.sqrt_eq_rpow] at v
    exact v
  have fifth : 100*x^(1/5:ℝ)≤t := by
    have quart : x^(1/4:ℝ)=w := by
      dsimp [w,t]; rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul x0.le]; norm_num
    have mon := Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (1/5:ℝ)≤1/4)
    rw [quart] at mon
    nlinarith only [mul_nonneg (sub_nonneg.mpr w100) w0.le,mon,ws]
  have small (a : ℝ) : Chebyshev.psi (x^a) ≤ 6*x^a :=
    (Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg x0.le _)).trans
      (mul_le_mul_of_nonneg_right (by linarith [log_four_small]) (Real.rpow_nonneg x0.le _))
  have cp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [← one_div,← one_div,← one_div,← Real.sqrt_eq_rpow] at cp
  change Chebyshev.psi x-Chebyshev.theta x ≤ 2*t
  linarith only [cp,psi2,small (1/3),small (1/5),cub,fifth,t0]

theorem log_at_scale {X : ℝ} (hx : 200000000≤X) :
    700*Real.log X ≤ Real.sqrt X := by
  have xp : 0<X := by linarith
  have r : (14000:ℝ)≤Real.sqrt X := (Real.le_sqrt (by norm_num) xp.le).mpr (by linarith)
  have ll := log_from_base (b:=14000) (c:=10) (by norm_num) r (by norm_num)
    (exp_comparison 10 (by norm_num) (by norm_num))
  rw [Real.log_sqrt xp.le] at ll
  linarith

theorem no_lower_pair_below_weak_cutoff {p a : ℕ} (hp : 100000000≤p) (small : a≤p)
    (budget : 288*(a:ℝ)*Real.log ((2*p:ℕ):ℝ) ≤ ((2*p:ℕ):ℝ))
    (bad : ¬lowerPair p a) :
    GoldbachDensityTransfer.mangoldtConvolution (p+a) ≤ (1/20:ℝ)*((2*p:ℕ):ℝ) := by
  let n := p+a
  let X : ℝ := ((2*p:ℕ):ℝ)
  have nbig : (10:ℝ)^8 ≤ (n:ℝ) := by exact_mod_cast (by dsimp [n]; omega : 10^8≤n)
  have xbig : 200000000≤X := by
    change (200000000:ℝ)≤((2*p:ℕ):ℝ)
    exact_mod_cast (by omega : 200000000≤2*p)
  have le : (n:ℝ)≤X := by
    change (n:ℝ)≤((2*p:ℕ):ℝ)
    exact_mod_cast (by dsimp [n]; omega : n≤2*p)
  have npos : (0:ℝ)<n := by linarith
  have ln := Real.log_le_log npos le
  have lx : 0≤Real.log X := Real.log_nonneg (by linarith)
  have sq := Real.sq_sqrt (by linarith : 0≤X)
  have clean := proper_power_mass nbig
  have edge : Chebyshev.psi a≤6*(a:ℝ) := (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg a)).trans
    (mul_le_mul_of_nonneg_right (by linarith [log_four_small]) (Nat.cast_nonneg a))
  have sm := Real.sqrt_le_sqrt le
  have scaled := mul_le_mul_of_nonneg_right (log_at_scale xbig) (Real.sqrt_nonneg X)
  have bound := no_lower_pair_mass (by omega : 1≤p) bad
  change GoldbachDensityTransfer.mangoldtConvolution n ≤ _
  apply bound.trans
  change 2*(Chebyshev.psi n-Chebyshev.theta n+Chebyshev.psi a)*Real.log n ≤ (1/20:ℝ)*X
  calc
    _ ≤ 2*(2*Real.sqrt X+6*(a:ℝ))*Real.log X := by gcongr; linarith
    _ ≤ _ := by change 288*(a:ℝ)*Real.log X ≤ X at budget; nlinarith only [scaled,sq,budget,xbig]

theorem badAnchors_after_certificate {p H : ℕ} (large : 100000000≤p) (pp : p.Prime)
    (below : H<p) (width : 288*(H:ℝ)*Real.log ((2*p:ℕ):ℝ) ≤ ((2*p:ℕ):ℝ)) :
    (badAnchors p H).card ≤ (weakTargets (1/20) (2*p)).card := by
  classical
  apply card_le_card_of_injOn (fun a => p+a)
  · intro a ha
    obtain ⟨inA,bad⟩ := mem_filter.mp ha
    obtain ⟨ne,mem⟩ := mem_erase.mp inA
    obtain ⟨al,pa⟩ := Nat.mem_primesLE.mp mem
    have two := pa.two_le
    have lx : 0≤Real.log ((2*p:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤2*p))
    have budget : 288*(a:ℝ)*Real.log ((2*p:ℕ):ℝ) ≤ ((2*p:ℕ):ℝ) :=
      le_trans (by gcongr) width
    change p+a ∈ weakTargets (1/20) (2*p)
    simp only [weakTargets,mem_filter,mem_range]
    exact ⟨by omega,by omega,(pp.odd_of_ne_two (by omega)).add_odd (pa.odd_of_ne_two ne),
      no_lower_pair_below_weak_cutoff large (al.trans below.le) budget bad⟩
  · intro a _ b _ h
    exact Nat.add_left_cancel h

private theorem log_fractional_bound {X : ℝ} (hx : 200000000≤X) :
    100/9*(Real.log X)^2 ≤ X^(7/16:ℝ) := by
  have xp : 0<X := by linarith
  let z := X^(7/32:ℝ)
  have z0 : 0<z := Real.rpow_pos_of_pos xp _
  have z64 : 64≤z := by
    apply le_of_pow_le_pow_left₀ (by decide : (32:ℕ)≠0) z0.le
    dsimp [z]
    rw [← Real.rpow_mul_natCast xp.le,show (7/32:ℝ)*(32:ℕ)=(7:ℕ) by norm_num,Real.rpow_natCast]
    exact le_trans (by norm_num : (64:ℝ)^32 ≤ (200000000:ℝ)^7) (pow_le_pow_left₀ (by norm_num) hx 7)
  have log64 : Real.log 64 ≤ 21/5 := by
    rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have h := log_from_base (b:=64) (c:=21/5) (by norm_num) z64 (by norm_num) log64
  have lz : Real.log z = 7/32*Real.log X := Real.log_rpow xp _
  have small : Real.log X ≤ 3/10*z := by linarith
  have sq := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1≤X)) small 2
  have zz : z^2=X^(7/16:ℝ) := by dsimp [z]; rw [← Real.rpow_mul_natCast xp.le]; norm_num
  nlinarith only [sq,zz]

theorem anchor_surplus {X : ℝ} (large : 200000000≤X) :
    let H := ⌊X/(288*Real.log X)⌋₊
    X^(9/16:ℝ)/48 < ((H.primesLE.erase 2).card:ℝ) := by
  let L := Real.log X
  let H := ⌊X/(288*L)⌋₊
  let R := X^(9/16:ℝ)
  let Z := X^(7/16:ℝ)
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have l1 : 1≤L := by
    apply (Real.le_log_iff_exp_le xp).mpr
    linarith [Real.exp_one_lt_d9]
  have lp : 0<L := by linarith
  have sx : 14000≤Real.sqrt X := (Real.le_sqrt (by norm_num) xp.le).mpr (by linarith)
  have rbig : 14000 ≤ R := sx.trans (by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le x1 (by norm_num))
  have rpos : 0<R := by linarith
  have split : R*Z=X := by dsimp [R,Z]; rw [← Real.rpow_add xp]; norm_num
  have logSq : 100/9*L^2≤Z := log_fractional_bound large
  have Lsize : 700*L≤Real.sqrt X := log_at_scale large
  have sb := Real.sq_sqrt xp.le
  have Hge : 4≤H := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity : 0<288*L)).mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right Lsize (Real.sqrt_nonneg X),
      mul_nonneg (sub_nonneg.mpr sx) lp.le,sb,lp]
  have Hle : (H:ℝ)≤X := (Nat.floor_le (by positivity : 0≤X/(288*L))).trans (by
    apply div_le_self xp.le; linarith)
  have floor := (div_lt_iff₀ (by positivity : 0<288*L)).mp (Nat.lt_floor_add_one (X/(288*L)))
  have logH := Real.log_le_log (by exact_mod_cast (by omega : 0<H) : 0<(H:ℝ)) Hle
  have primes := Chebyshev.pi_ge_of_four_le Hge
  rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1<H) : (1:ℝ)<H))] at primes
  have c2 : 2∈H.primesLE := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
  have card := card_erase_add_one c2
  rw [Nat.primesLE_card_eq_primeCounting] at card
  have cardR : (H.primeCounting:ℝ) = ((H.primesLE.erase 2).card:ℝ)+1 := by exact_mod_cast card.symm
  have l2 : (2/3:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have cnt : (2/3:ℝ)*H ≤ (H.primeCounting:ℝ)*L := by
    calc
      _ ≤ (H:ℝ)*Real.log 2 := by rw [mul_comm]; gcongr
      _ ≤ _ := primes.trans (mul_le_mul_of_nonneg_left logH (Nat.cast_nonneg _))
  change R/48 < ((H.primesLE.erase 2).card:ℝ)
  by_contra! failure
  have bound : (2/3:ℝ)*H ≤ (R/48+1)*L :=
    cnt.trans (mul_le_mul_of_nonneg_right (by rw [cardR]; linarith) lp.le)
  have high := mul_le_mul_of_nonneg_left logSq rpos.le
  change X < ((H:ℝ)+1)*(288*L) at floor
  have b := mul_le_mul_of_nonneg_right bound lp.le
  have smallTerm := mul_nonneg (show 0≤R-14000 by linarith) (sq_nonneg L)
  have Lsq := mul_nonneg (sub_nonneg.mpr l1) lp.le
  nlinarith only [floor,b,high,split,smallTerm,Lsq,sq_pos_of_pos lp]

theorem witness_of_fewer_bad {p H : ℕ} (h7 : 7≤p) (pp : p.Prime) (smaller : H<p)
    (more : (badAnchors p H).card < (H.primesLE.erase 2).card) : witnessed (support p) p := by
  classical
  have ex : ∃ a∈H.primesLE.erase 2, lowerPair p a := by
    by_contra! bad
    have eq : badAnchors p H=H.primesLE.erase 2 := by
      ext i; simp only [badAnchors,mem_filter,and_iff_left_iff_imp]; exact bad i
    rw [eq] at more
    omega
  obtain ⟨a,ha,b,c,pb,pc,bl,cl,eq⟩ := ex
  obtain ⟨ne,hm⟩ := mem_erase.mp ha
  obtain ⟨al,pa⟩ := Nat.mem_primesLE.mp hm
  have ao := pa.odd_of_ne_two ne
  have sumEven := (pp.odd_of_ne_two (by omega)).add_odd ao
  have odds {b c : ℕ} (pb : b.Prime) (pc : c.Prime) (e : p+a=b+c) : b≠2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := sumEven
    by_cases ec : c=2
    · omega
    · obtain ⟨j,hj⟩ := pc.odd_of_ne_two ec
      omega
  have memb {u : ℕ} (pr : u.Prime) (ne : u≠2) (lt : u<p) : u∈support p :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := pr.two_le; omega,lt.le⟩,pr,pr.odd_of_ne_two ne⟩
  exact ⟨a,memb pa ne (al.trans_lt smaller),b,memb pb (odds pb pc eq) bl,
    c,memb pc (odds pc pb (by omega)) cl,al.trans_lt smaller,bl,cl,eq⟩

theorem witness_of_weak_count {p : ℕ} (large : 100000000≤p) (pp : p.Prime)
    (few : ((weakTargets (1/20) (2*p)).card : ℝ) ≤ ((2*p:ℕ):ℝ)^(9/16:ℝ)/48) :
    witnessed (support p) p := by
  classical
  let X := ((2*p:ℕ):ℝ)
  let H := ⌊X/(288*Real.log X)⌋₊
  have xbig : 200000000≤X := by
    change (200000000:ℝ)≤((2*p:ℕ):ℝ)
    exact_mod_cast (by omega : 200000000≤2*p)
  have xp : 0<X := by linarith
  have ll : 1≤Real.log X := (Real.le_log_iff_exp_le xp).mpr (by linarith [Real.exp_one_lt_d9])
  have den : 0 < 288*Real.log X := by linarith
  have width := (le_div_iff₀ den).mp (Nat.floor_le (div_nonneg xp.le den.le))
  change (H:ℝ)*(288*Real.log X) ≤ X at width
  have xr : X=2*(p:ℝ) := by simp [X]
  have smaller : H<p := by
    by_contra! no
    have hr : (p:ℝ)≤H := by exact_mod_cast no
    nlinarith [mul_nonneg (sub_nonneg.mpr ll) (Nat.cast_nonneg (α:=ℝ) H)]
  have cap := badAnchors_after_certificate large pp smaller (by
    change 288*(H:ℝ)*Real.log X ≤ X
    linarith only [width])
  have more : (badAnchors p H).card < (H.primesLE.erase 2).card := by
    exact_mod_cast ((Nat.cast_le.mpr cap).trans few).trans_lt (anchor_surplus xbig)
  exact witness_of_fewer_bad (by omega) pp smaller more

end PrimeRelations.ShortAnchor
end

section
namespace PrimeRelations.SignedBridge

open Finset Real ArithmeticFunction
open scoped Classical

noncomputable def signedCount (p : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 p, ∑ b ∈ Icc a p,
    exp (-(a:ℝ)/p)*vonMangoldt a*vonMangoldt b*vonMangoldt (p+a-b)

private theorem charge_coordinate {p a : ℕ}
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (ha1 : 1 ≤ a) :
    ∑ b ∈ Icc a p, w (p+a-b) ≤ ∑ b ∈ Icc 1 p, w b := by
  let S := Icc a p
  have reflect : (S.image (fun b => p+a-b)) = S := by
    ext b; constructor
    · rintro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨h1,h2⟩ := mem_Icc.mp hj
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro hb
      obtain ⟨h1,h2⟩ := mem_Icc.mp hb
      exact mem_image.mpr ⟨p+a-b,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  have inject : Set.InjOn (fun b => p+a-b) (S : Set ℕ) := by
    intro i hi j hj eq
    have h1 := (mem_Icc.mp hi).2
    have h2 := (mem_Icc.mp hj).2
    change p+a-i=p+a-j at eq
    omega
  change ∑ b ∈ S, w (p+a-b) ≤ _
  rw [← sum_image inject, reflect]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc ha1 le_rfl) (fun n _ _ => hw n)

theorem count_without_witness {p : ℕ} (hp : 10^8 ≤ p) (missing : ¬witnessed (support p) p) :
    signedCount p ≤ 3*(p:ℝ)*(Real.log p)^2*(2*sqrt p+2*Real.log p) := by
  classical
  let L := log (p:ℝ)
  let A := Icc 1 p
  let bad := fun n : ℕ =>
    (if n.Prime then 0 else vonMangoldt n) +
    (if n=2 then vonMangoldt n else 0) + (if n=p then vonMangoldt n else 0)
  let W := ∑ n ∈ A, bad n
  have lpos : 0 ≤ L := log_nonneg (by exact_mod_cast (show 1≤p by omega))
  have bound (n : ℕ) (hn : n ∈ A) : vonMangoldt n ≤ L :=
    vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast (mem_Icc.mp hn).1)
      (by exact_mod_cast (mem_Icc.mp hn).2))
  have nonneg (n : ℕ) : 0 ≤ bad n := by dsimp [bad]; split_ifs <;> positivity
  have clean (n : ℕ) (hn : n ∈ A) (lt : bad n < vonMangoldt n) :
      n ∈ support p ∧ n<p := by
    have edge := (mem_Icc.mp hn).2
    have h : n.Prime ∧ n≠2 ∧ n≠p := by
      dsimp only [bad] at lt
      split_ifs at lt <;> simp_all
      all_goals linarith only [lt,(vonMangoldt_nonneg (n:=2)),(vonMangoldt_nonneg (n:=p))]
    have odd := h.1.odd_of_ne_two h.2.1
    have lo := h.1.two_le
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,edge⟩,h.1,odd⟩,by omega⟩
  have point (a : ℕ) (ha : a∈A) (b : ℕ) (hb : b∈Icc a p) :
      exp (-(a:ℝ)/p)*vonMangoldt a*vonMangoldt b*vonMangoldt (p+a-b) ≤
      (bad a+bad b+bad (p+a-b))*L^2 := by
    let c := p+a-b
    obtain ⟨a1,ap⟩ := mem_Icc.mp ha
    obtain ⟨ab,bp⟩ := mem_Icc.mp hb
    have bm : b∈A := mem_Icc.mpr ⟨by omega,bp⟩
    have cm : c∈A := mem_Icc.mpr ⟨by dsimp [c]; omega,by dsimp [c]; omega⟩
    have spends : vonMangoldt a≤bad a ∨ vonMangoldt b≤bad b ∨ vonMangoldt c≤bad c := by
      by_contra! all
      obtain ⟨am,al⟩ := clean a ha all.1
      obtain ⟨bm,bl⟩ := clean b bm all.2.1
      obtain ⟨cm,cl⟩ := clean c cm all.2.2
      exact missing ⟨a,am,b,bm,c,cm,al,bl,cl,by dsimp [c]; omega⟩
    have weight : exp (-(a:ℝ)/p) ≤ 1 := exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg a)) (Nat.cast_nonneg p))
    have product : vonMangoldt a*vonMangoldt b*vonMangoldt c ≤ (bad a+bad b+bad c)*L^2 := by
      have aa := bound a ha
      have bb := bound b bm
      have cc := bound c cm
      rcases spends with h | h | h
      · calc
          _ ≤ bad a*L*L := by gcongr
          _ ≤ _ := by nlinarith only [mul_nonneg (nonneg b) (sq_nonneg L),
            mul_nonneg (nonneg c) (sq_nonneg L)]
      · calc
          _ ≤ L*bad b*L := by gcongr
          _ ≤ _ := by nlinarith only [mul_nonneg (nonneg a) (sq_nonneg L),
            mul_nonneg (nonneg c) (sq_nonneg L)]
      · calc
          _ ≤ L*L*bad c := by gcongr
          _ ≤ _ := by nlinarith only [mul_nonneg (nonneg a) (sq_nonneg L),
            mul_nonneg (nonneg b) (sq_nonneg L)]
    change _ ≤ (bad a+bad b+bad c)*L^2
    apply le_trans _ product
    rw [mul_assoc,mul_assoc]
    simpa [mul_assoc,c] using mul_le_mul_of_nonneg_right weight
      (show 0 ≤ vonMangoldt a*(vonMangoldt b*vonMangoldt c) by positivity)
  have mass : W ≤ 2*sqrt p+2*L := by
    have head : (∑ n ∈ A, if n.Prime then 0 else vonMangoldt n) =
        Chebyshev.psi p-Chebyshev.theta p := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter]
      have same : A=Ioc 0 p := by ext; simp [A,Nat.succ_le_iff]
      simp [same,ite_not]
    have two : 2∈A := mem_Icc.mpr ⟨by decide,by omega⟩
    have endp : p∈A := mem_Icc.mpr ⟨by omega,le_rfl⟩
    have m := ShortAnchor.proper_power_mass (x:=(p:ℝ)) (by exact_mod_cast hp)
    dsimp only [W,bad]; simp only [sum_add_distrib]
    rw [head]; simp [two,endp]
    linarith only [m,bound 2 two,bound p endp]
  have rowBound (a : ℕ) (ha : a∈A) :
      (∑ b ∈ Icc a p, (bad a+bad b+bad (p+a-b))*L^2) ≤
        ((p:ℝ)*bad a+W+W)*L^2 := by
    rw [← sum_mul,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
    have am := mem_Icc.mp ha
    have sz : ((Icc a p).card:ℝ) ≤ (p:ℝ) := by
      exact_mod_cast (show (Icc a p).card ≤ p by rw [Nat.card_Icc]; omega)
    have mid : (∑ b ∈ Icc a p,bad b) ≤ W := sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc am.1 le_rfl) (fun n _ _ => nonneg n)
    gcongr
    exact charge_coordinate bad nonneg am.1
  have total := sum_le_sum (fun a ha => (sum_le_sum (point a ha)).trans (rowBound a ha))
  change signedCount p ≤ (∑ a ∈ A, ((p:ℝ)*bad a+W+W)*L^2) at total
  rw [← sum_mul,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at total
  have card : A.card=p := by simp [A]
  rw [card] at total
  change signedCount p ≤ ((p:ℝ)*W+p*W+p*W)*L^2 at total
  change signedCount p ≤ 3*(p:ℝ)*L^2*(2*sqrt p+2*L)
  have cost := mul_le_mul_of_nonneg_left mass (show 0≤3*(p:ℝ)*L^2 by positivity)
  exact total.trans (by linarith only [cost])

theorem witness_of_signed_count {p : ℕ} (hp : 10^20 ≤ p)
    (mass : (p:ℝ)^2/1000 ≤ signedCount p) : witnessed (support p) p := by
  by_contra missing
  have cap := count_without_witness (by omega : 10^8≤p) missing
  exact (not_lt_of_ge (mass.trans cap)) (exceptional_mass_budget (by exact_mod_cast hp))

end PrimeRelations.SignedBridge
end

section
namespace PrimeRelations.SignedBridge

open Finset MeasureTheory Real ArithmeticFunction
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def sharpFourierSum (p : ℕ) (α : AddCircle (1 : ℝ)) : ℂ :=
  ∑ n ∈ Icc 1 p, (vonMangoldt n : ℂ) * fourier (n : ℤ) α

noncomputable def anchorWeight (p n : ℕ) : ℝ :=
  exp (-(n : ℝ) / p) * vonMangoldt n

theorem anchorWeight_nonneg (p n : ℕ) : 0 ≤ anchorWeight p n :=
  mul_nonneg (exp_pos _).le vonMangoldt_nonneg

@[simp] theorem anchorWeight_zero (p : ℕ) : anchorWeight p 0 = 0 := by
  simp [anchorWeight]

noncomputable def anchorFourierSum (p : ℕ) (α : AddCircle (1 : ℝ)) : ℂ :=
  ∑' n : ℕ, (anchorWeight p n : ℂ) * fourier (n : ℤ) α

noncomputable def signedFourierIntegral (p : ℕ) : ℂ :=
  ∫ α : AddCircle (1 : ℝ), sharpFourierSum p α ^ 2 * conj (anchorFourierSum p α) *
    fourier (-(p : ℤ)) α ∂AddCircle.haarAddCircle

theorem summable_anchorWeight {p : ℕ} (hp : 0 < p) : Summable (anchorWeight p) := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  refine (summable_pow_mul_exp_neg_nat_mul 1 (one_div_pos.mpr hp')).of_nonneg_of_le
    (anchorWeight_nonneg p) (fun n => ?_)
  rw [pow_one, show -(1 / (p : ℝ)) * n = -(n : ℝ) / p by ring, anchorWeight, mul_comm]
  exact mul_le_mul_of_nonneg_right (vonMangoldt_le_log.trans (log_le_self (by positivity)))
    (exp_pos _).le

private theorem norm_character (n : ℤ) (α : AddCircle (1 : ℝ)) : ‖fourier n α‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private theorem sharp_square_coefficient (p k : ℕ) :
    fourierCoeff (fun α => sharpFourierSum p α ^ 2) (k : ℤ) =
      ∑ b ∈ Icc 1 p, ∑ c ∈ Icc 1 p,
        if b + c = k then (vonMangoldt b : ℂ) * (vonMangoldt c : ℂ) else 0 := by
  let term (b c : ℕ) : AddCircle (1 : ℝ) → ℂ :=
    ((vonMangoldt b : ℂ) * (vonMangoldt c : ℂ)) •
      (fourier ((b : ℤ) + c) : AddCircle (1 : ℝ) → ℂ)
  have ht (b c : ℕ) : Continuous (term b c) := by
    exact (fourier ((b : ℤ) + c)).continuous.const_smul _
  have expand : (fun α => sharpFourierSum p α ^ 2) =
      ∑ b ∈ Icc 1 p, ∑ c ∈ Icc 1 p, term b c := by
    funext α
    simp only [sharpFourierSum, pow_two, Finset.sum_apply, sum_mul, mul_sum]
    refine sum_congr rfl (fun b _ => sum_congr rfl (fun c _ => ?_))
    simp only [term, Pi.smul_apply, smul_eq_mul, fourier_add]
    ring
  rw [expand, fourierCoeff.sum _ _ (fun b _ =>
    integrable_finsetSum' _ (fun c _ => (ht b c).integrable_of_hasCompactSupport
      (.of_compactSpace _)))]
  rw [Finset.sum_apply]
  refine sum_congr rfl (fun b _ => ?_)
  rw [fourierCoeff.sum _ _ (fun c _ => (ht b c).integrable_of_hasCompactSupport
    (.of_compactSpace _))]
  rw [Finset.sum_apply]
  refine sum_congr rfl (fun c _ => ?_)
  have hcast : (k : ℤ) = (b : ℤ) + c ↔ b + c = k := by
    rw [eq_comm (a := (k : ℤ))]
    exact_mod_cast Iff.rfl
  simp only [term, fourierCoeff.const_smul, fourierCoeff_fourier, Pi.single_apply, hcast]
  split_ifs <;> simp

private noncomputable def anchorContribution (p a : ℕ) (α : AddCircle (1 : ℝ)) : ℂ :=
  sharpFourierSum p α ^ 2 * (anchorWeight p a : ℂ) * fourier (-(p : ℤ) - a) α

private theorem continuous_anchorContribution (p a : ℕ) : Continuous (anchorContribution p a) := by
  have hF : Continuous (sharpFourierSum p) := by
    exact continuous_finsetSum _ (fun n _ => (fourier (n : ℤ)).continuous.const_mul _)
  exact ((hF.pow 2).mul continuous_const).mul (fourier _).continuous

private theorem integral_anchorContribution (p a : ℕ) :
    (∫ α, anchorContribution p a α ∂AddCircle.haarAddCircle) =
      (anchorWeight p a : ℂ) *
        ∑ b ∈ Icc 1 p, ∑ c ∈ Icc 1 p,
          if b + c = p + a then (vonMangoldt b : ℂ) * (vonMangoldt c : ℂ) else 0 := by
  rw [← sharp_square_coefficient, fourierCoeff, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with α
  simp only [anchorContribution, smul_eq_mul]
  rw [show (-(p : ℤ) - a) = -((p + a : ℕ) : ℤ) by push_cast; ring]
  ring

private theorem integral_eq_tsum_contributions {p : ℕ} (hp : 0 < p) :
    signedFourierIntegral p = ∑' a, ∫ α, anchorContribution p a α ∂AddCircle.haarAddCircle := by
  have hn (a : ℕ) (α : AddCircle (1 : ℝ)) :
      ‖anchorContribution p a α‖ = ‖sharpFourierSum p α‖ ^ 2 * anchorWeight p a := by
    simp only [anchorContribution, norm_mul, norm_pow, norm_character, Complex.norm_real,
      Real.norm_of_nonneg (anchorWeight_nonneg p a), mul_one]
  have hs : Summable (fun a => ∫ α, ‖anchorContribution p a α‖ ∂AddCircle.haarAddCircle) := by
    simp_rw [hn, integral_mul_const]
    exact (summable_anchorWeight hp).mul_left _
  rw [integral_tsum_of_summable_integral_norm (fun a =>
    (continuous_anchorContribution p a).integrable_of_hasCompactSupport (.of_compactSpace _)) hs]
  apply integral_congr_ae
  filter_upwards [] with α
  have conj_anchor : conj (anchorFourierSum p α) =
      ∑' a : ℕ, (anchorWeight p a : ℂ) * fourier (-(a : ℤ)) α := by
    unfold anchorFourierSum
    rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
    simp only [Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, fourier_neg]
  change sharpFourierSum p α ^ 2 * conj (anchorFourierSum p α) * fourier (-(p : ℤ)) α = _
  rw [conj_anchor, ← tsum_mul_left, ← tsum_mul_right]
  apply tsum_congr
  intro a
  simp only [anchorContribution, sub_eq_add_neg, fourier_add]
  ring

private theorem contribution_eq_zero_of_notMem {p a : ℕ} (ha : a ∉ Icc 1 p) :
    (∫ α, anchorContribution p a α ∂AddCircle.haarAddCircle) = 0 := by
  rw [integral_anchorContribution]
  by_cases hz : a = 0
  · simp [hz]
  have hap : p < a := by simpa [mem_Icc, Nat.one_le_iff_ne_zero, hz] using ha
  apply mul_eq_zero_of_right
  refine sum_eq_zero (fun b hb => sum_eq_zero (fun c hc => ?_))
  have hbp := (mem_Icc.mp hb).2
  have hcp := (mem_Icc.mp hc).2
  rw [ite_eq_right (by omega)]

private theorem contribution_eq_row {p a : ℕ} (ha : a ∈ Icc 1 p) :
    (∫ α, anchorContribution p a α ∂AddCircle.haarAddCircle) =
      ∑ b ∈ Icc a p, ((anchorWeight p a * vonMangoldt b * vonMangoldt (p + a - b) : ℝ) : ℂ) := by
  have ha1 := (mem_Icc.mp ha).1
  rw [integral_anchorContribution, mul_sum]
  refine (sum_subset (Icc_subset_Icc_left ha1) (fun b hb hb' => ?_)).symm.trans ?_
  · apply mul_eq_zero_of_right
    have hab : b < a := by simpa [mem_Icc, (mem_Icc.mp hb).2] using hb'
    refine sum_eq_zero (fun c hc => ?_)
    have hcp := (mem_Icc.mp hc).2
    rw [ite_eq_right (by omega)]
  refine sum_congr rfl (fun b hb => ?_)
  obtain ⟨hab, hbp⟩ := mem_Icc.mp hb
  have hc : p + a - b ∈ Icc 1 p := mem_Icc.mpr ⟨by omega, by omega⟩
  rw [sum_eq_single_of_mem _ hc (fun c _ hne => ite_eq_right (by omega)), ite_eq_left (by omega)]
  push_cast
  ring

private theorem signedFourierIntegral_eq_sum_contributions {p : ℕ} (hp : 0 < p) :
    signedFourierIntegral p = ∑ a ∈ Icc 1 p,
      ∫ α, anchorContribution p a α ∂AddCircle.haarAddCircle := by
  rw [integral_eq_tsum_contributions hp, tsum_eq_sum (s := Icc 1 p)
    (fun _ ha => contribution_eq_zero_of_notMem ha)]

theorem signedFourierIntegral_eq_truncated {p : ℕ} (hp : 0 < p) :
    signedFourierIntegral p = ∫ α : AddCircle (1 : ℝ), sharpFourierSum p α ^ 2 *
      conj (∑ a ∈ Icc 1 p, (anchorWeight p a : ℂ) * fourier (a : ℤ) α) *
      fourier (-(p : ℤ)) α ∂AddCircle.haarAddCircle := by
  rw [signedFourierIntegral_eq_sum_contributions hp, ← integral_finsetSum (Icc 1 p)
    (fun a _ => (continuous_anchorContribution p a).integrable_of_hasCompactSupport
      (.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards [] with α
  simp only [map_sum, map_mul, Complex.conj_ofReal, ← fourier_neg, mul_sum, sum_mul]
  refine sum_congr rfl (fun a _ => ?_)
  simp only [anchorContribution, sub_eq_add_neg, fourier_add]
  ring

theorem signedFourierIntegral_eq_signedCount {p : ℕ} (hp : 0 < p) :
    signedFourierIntegral p = (signedCount p : ℂ) := by
  rw [signedFourierIntegral_eq_sum_contributions hp]
  simp only [signedCount, Complex.ofReal_sum]
  exact sum_congr rfl (fun _ ha => contribution_eq_row ha)

end PrimeRelations.SignedBridge
end

section
namespace PrimeRelations.SignedBridge

open Finset MeasureTheory Real Filter Topology ArithmeticFunction

noncomputable section

private def moment (k : ℕ) (u : ℝ) := u ^ k * exp (-u)

private theorem moment_integrable (k : ℕ) : IntegrableOn (moment k) (Set.Ioi 0) := by
  unfold moment
  simpa only [Real.rpow_natCast, Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_rpow (s := (k : ℝ)) (p := 1) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num))

private theorem moment_integral (k : ℕ) :
    ∫ u in Set.Ioi 0, moment k u = k.factorial := by
  simpa [moment, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] using
    (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := 1)
      (by positivity) (by norm_num))

private def majorant (u : ℝ) :=
  moment 0 u + (1 + 2/46) * moment 1 u +
    (2/46 + 1/46^2) * moment 2 u + (1/46^2) * moment 3 u

private theorem majorant_factor (u : ℝ) :
    majorant u = exp (-u) * (1+u) * (1+u/46)^2 := by
  unfold majorant moment
  ring

private theorem majorant_integrable : IntegrableOn majorant (Set.Ioi 0) :=
  (((moment_integrable 0).add ((moment_integrable 1).const_mul _)).add
    ((moment_integrable 2).const_mul _)).add ((moment_integrable 3).const_mul _)

private theorem majorant_integral : (∫ u in Set.Ioi 0, majorant u) ≤ 2.14 := by
  unfold majorant
  rw [integral_add, integral_add, integral_add]
  rotate_left
  · exact moment_integrable 0
  · exact (moment_integrable 1).const_mul _
  · exact (moment_integrable 0).add ((moment_integrable 1).const_mul _)
  · exact (moment_integrable 2).const_mul _
  · exact ((moment_integrable 0).add ((moment_integrable 1).const_mul _)).add ((moment_integrable 2).const_mul _)
  · exact (moment_integrable 3).const_mul _
  simp only [integral_const_mul, moment_integral]
  norm_num [Nat.factorial]

private theorem majorant_vanishes : Tendsto majorant atTop (𝓝 0) := by
  have hm (k : ℕ) : Tendsto (moment k) atTop (𝓝 0) := tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  unfold majorant
  simpa only [mul_zero, add_zero] using ((((hm 0).add ((hm 1).const_mul (1+2/46))).add
    ((hm 2).const_mul (2/46+1/46^2))).add ((hm 3).const_mul (1/46^2)))

private theorem envelope_le {L u : ℝ} (hL : 46 ≤ L) (hu : 0 ≤ u) :
    exp (-u) * √u * (L + max 0 (log u))^2 ≤ L^2 * majorant u := by
  have l0 : 0 ≤ L := by linarith
  have root : √u ≤ 1+u := by nlinarith [sq_sqrt hu, sq_nonneg (√u-1)]
  have lu : max 0 (log u) ≤ u := max_le hu (log_le_self hu)
  have h : L + max 0 (log u) ≤ L * (1+u/46) := by
    nlinarith only [lu, mul_nonneg (sub_nonneg.mpr hL) hu]
  have h2 := pow_le_pow_left₀ (add_nonneg l0 (le_max_left ..)) h 2
  rw [majorant_factor]
  calc
    _ ≤ exp (-u) * (1+u) * (L * (1+u/46))^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left root (exp_pos _).le) h2 (sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem laplace_weighted_envelope {L : ℝ} (hL : 46 ≤ L) :
    (∫ u in Set.Ioi 0, exp (-u) * √u * (1 + max 0 (log u)/L)^2) ≤ 2.14 := by
  have pos : 0 < L := by linarith
  have le : ∀ᵐ u ∂volume.restrict (Set.Ioi (0:ℝ)),
      exp (-u) * √u * (1 + max 0 (log u)/L)^2 ≤ majorant u := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    apply le_of_mul_le_mul_left (a := L^2) _ (sq_pos_of_pos pos)
    convert envelope_le hL (Set.mem_Ioi.mp hu).le using 1
    field_simp
  have hi : IntegrableOn (fun u : ℝ => exp (-u) * √u * (1 + max 0 (log u)/L)^2) (Set.Ioi 0) := by
    apply majorant_integrable.mono' (by fun_prop)
    filter_upwards [le] with u hu
    rwa [Real.norm_of_nonneg (by positivity)]
  exact (integral_mono_ae hi majorant_integrable le).trans majorant_integral

private def exponent (t : ℝ) : ℂ := -1 + 2 * ((π*t : ℝ) : ℂ) * Complex.I

private def weight (t u : ℝ) : ℂ := Complex.exp (exponent t * (u : ℂ))

private theorem weight_norm (t u : ℝ) : ‖weight t u‖ = exp (-u) := by
  simp [weight, exponent, Complex.norm_exp, Complex.mul_re]

private theorem exponent_norm (t : ℝ) : ‖exponent t‖ ≤ 1+2*π*|t| := by
  apply (norm_add_le ..).trans_eq
  simp [Real.norm_eq_abs, abs_of_pos pi_pos, mul_assoc]

private theorem weight_deriv (t P x : ℝ) :
    HasDerivAt (fun y => weight t (y/P)) (weight t (x/P) * (exponent t / P)) x := by
  have castD : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h := ((castD.div_const (P : ℂ)).const_mul (exponent t)).cexp
  unfold weight
  simp_rw [Complex.ofReal_div]
  simpa only [div_eq_mul_inv, one_mul] using h

private theorem weighted_prefix_bound (gm : PrefixGMInput) (grh : PrefixGRH)
    {P : ℝ} {q h : ℕ} (hP : 10^20 ≤ P) (hq : 0 < q) (hc : h.Coprime q)
    (cut : (q : ℝ) ≤ 1.1 * (log P)^2) (t u : ℝ) (hu : 0 ≤ u) :
    ‖weight t u * rationalPrefixError q h (P*u)‖ ≤
      (0.09 * q.totient * √P * (log P)^2) * majorant u := by
  have pp : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have b := rational_prefix_discrepancy gm grh hP (mul_nonneg pp.le hu) hq hc cut
  rw [mul_div_cancel_left₀ _ pp.ne', sqrt_mul pp.le] at b
  rw [norm_mul, weight_norm]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left b (exp_pos _).le
    _ = (0.09 * q.totient * √P) * (exp (-u) * √u * (log P + max 0 (log u))^2) := by ring
    _ ≤ _ := by
      rw [mul_assoc (0.09 * (q.totient : ℝ) * √P)]
      exact mul_le_mul_of_nonneg_left (envelope_le (log_bridge_range hP) hu) (by positivity)

private theorem prefix_measurable (q h : ℕ) : Measurable (rationalPrefixError q h) := by
  unfold rationalPrefixError
  exact ((measurable_of_countable (fun N : ℕ => ∑ n ∈ Icc 1 N,
    (vonMangoldt n : ℂ) * prefixPhase q h n)).comp measurable_id.nat_floor).sub (by fun_prop)

private theorem weight_continuous (t : ℝ) : Continuous (weight t) := by
  unfold weight
  fun_prop

private def remainder (q h : ℕ) (t P u : ℝ) : ℂ :=
  weight t u * rationalPrefixError q h (P*u)

private theorem remainder_measurable (q h : ℕ) (t P : ℝ) :
    Measurable (remainder q h t P) :=
  (weight_continuous t).measurable.mul ((prefix_measurable q h).comp (by fun_prop))

private theorem anchor_term_eq (p q h n : ℕ) (t : ℝ) :
    weight t ((n : ℝ)/p) * ((vonMangoldt n : ℂ) * prefixPhase q h n) =
      (anchorWeight p n : ℂ) * fourier (n : ℤ)
        (((h / q + t / p : ℝ) : AddCircle (1 : ℝ))) := by
  rw [fourier_coe_apply]
  unfold weight exponent anchorWeight prefixPhase
  push_cast
  conv_lhs => rw [mul_left_comm]
  conv_rhs => rw [mul_comm (Complex.exp _) ((vonMangoldt n : ℝ) : ℂ), mul_assoc]
  apply congrArg (fun z : ℂ => (vonMangoldt n : ℂ) * z)
  rw [← Complex.exp_add, ← Complex.exp_add]
  apply congrArg Complex.exp
  ring

private theorem anchor_partial_tendsto {p : ℕ} (hp : 0 < p) (q h : ℕ) (t : ℝ) :
    Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N,
      weight t ((n : ℝ)/p) * ((vonMangoldt n : ℂ) * prefixPhase q h n)) atTop
      (𝓝 (anchorFourierSum p (((h/q + t/p : ℝ) : AddCircle (1:ℝ))))) := by
  let α : AddCircle (1 : ℝ) := ((h/q + t/p : ℝ) : AddCircle (1:ℝ))
  let a := fun n : ℕ => (anchorWeight p n : ℂ) * fourier (n : ℤ) α
  have normA (n : ℕ) : ‖a n‖ = anchorWeight p n := by
    simp [a, fourier_apply, Circle.norm_coe, Real.norm_of_nonneg (anchorWeight_nonneg p n)]
  have sumA : Summable a := Summable.of_norm (by simpa only [normA] using summable_anchorWeight hp)
  have sums (N : ℕ) : ∑ n ∈ Icc 1 N, a n = ∑ n ∈ range (N+1), a n := by
    rw [range_eq_Ico, Ico_add_one_right_eq_Icc, Icc_eq_cons_Ioc (Nat.zero_le N),
      sum_cons, show a 0 = 0 by simp [a], zero_add, ← Icc_add_one_left_eq_Ioc]
    rfl
  simp_rw [anchor_term_eq]
  change Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, a n) atTop (𝓝 (∑' n, a n))
  simp_rw [sums]
  exact sumA.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private theorem scaled_abel {P : ℝ} (pp : 0 < P) (q h : ℕ) (t : ℝ) (N : ℕ) :
    let M := ((moebius q : ℤ) : ℂ) / q.totient
    (∑ n ∈ Icc 1 N, weight t ((n : ℝ)/P) * ((vonMangoldt n : ℂ) * prefixPhase q h n)) -
      M * ((P : ℂ) * ∫ u in (0:ℝ)..((N : ℝ)/P), weight t u) =
    remainder q h t P ((N : ℝ)/P) -
      exponent t * ∫ u in (0:ℝ)..((N : ℝ)/P), remainder q h t P u := by
  intro M
  let w := fun y : ℝ => weight t (y/P)
  let dw := fun y : ℝ => w y * (exponent t / P)
  have hdw : Continuous dw := ((weight_continuous t).comp (continuous_id.div_const P)).mul continuous_const
  have eqn := rational_prefix_abel q h (Nat.cast_nonneg (α:=ℝ) N) w dw (weight_deriv t P) hdw
  dsimp only at eqn
  rw [Nat.floor_natCast] at eqn
  have model : (∫ y in (0:ℝ)..N, w y) = (P:ℂ) * ∫ u in (0:ℝ)..((N:ℝ)/P), weight t u := by
    simp only [w, intervalIntegral.integral_comp_div (weight t) pp.ne', zero_div]
    rfl
  have D (y : ℝ) : dw y * rationalPrefixError q h y =
      (exponent t / P) * remainder q h t P (y/P) := by
    simp only [dw, w, remainder, mul_div_cancel₀ y pp.ne']
    ring
  simp_rw [D] at eqn
  rw [model, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (remainder q h t P) pp.ne', zero_div] at eqn
  rw [eqn]
  simp only [remainder, mul_div_cancel₀ (N:ℝ) pp.ne', w, Complex.real_smul]
  field_simp [show (P : ℂ) ≠ 0 by exact_mod_cast pp.ne']

theorem rational_laplace_discrepancy (gm : PrefixGMInput) (grh : PrefixGRH)
    {p q h : ℕ} (hp : 10^20 ≤ (p : ℝ)) (hq : 0 < q) (hc : h.Coprime q)
    (cut : (q : ℝ) ≤ 1.1 * (Real.log p)^2) (t : ℝ) :
    ‖anchorFourierSum p (((h/q + t/p : ℝ) : AddCircle (1:ℝ))) -
      (((moebius q : ℤ) : ℂ) / q.totient) * (p : ℂ) * laplace t‖ ≤
      (0.09 * q.totient * √p * (Real.log p)^2) * 2.14 * (1 + 2*π*|t|) := by
  let P : ℝ := p
  let E : ℝ := 0.09 * q.totient * √P * (log P)^2
  let G := remainder q h t P
  let M := ((moebius q : ℤ) : ℂ) / q.totient
  have pp : 0 < P := lt_of_lt_of_le (by norm_num) hp
  have e0 : 0 ≤ E := by dsimp [E]; positivity
  have b (u : ℝ) (hu : 0 ≤ u) : ‖G u‖ ≤ E * majorant u :=
    weighted_prefix_bound gm grh hp hq hc cut t u hu
  have bae : ∀ᵐ u ∂volume.restrict (Set.Ioi (0:ℝ)), ‖G u‖ ≤ E * majorant u := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    exact b u (Set.mem_Ioi.mp hu).le
  have iG : IntegrableOn G (Set.Ioi 0) :=
    (majorant_integrable.const_mul E).mono' (remainder_measurable q h t P).aestronglyMeasurable bae
  have bG : ‖∫ u in Set.Ioi 0, G u‖ ≤ E * 2.14 := by
    apply (norm_integral_le_of_norm_le (majorant_integrable.const_mul E) bae).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left majorant_integral e0
  have endG : Tendsto G atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      ((eventually_ge_atTop (0:ℝ)).mono b)
    simpa using majorant_vanishes.const_mul E
  have upper : Tendsto (fun N : ℕ => (N : ℝ)/P) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const pp
  have iw : IntegrableOn (weight t) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simp [exponent, Complex.mul_re]) 0
  have limW := intervalIntegral_tendsto_integral_Ioi 0 iw upper
  have limG := intervalIntegral_tendsto_integral_Ioi 0 iG upper
  have left := (anchor_partial_tendsto (Nat.cast_pos.mp pp) q h t).sub
    ((limW.const_mul (P : ℂ)).const_mul M)
  have right := (endG.comp upper).sub (limG.const_mul (exponent t))
  have eqn := tendsto_nhds_unique (left.congr (fun N => scaled_abel pp q h t N)) right
  change anchorFourierSum p _ - M * ((P : ℂ) * laplace t) =
    0 - exponent t * (∫ u in Set.Ioi 0, G u) at eqn
  change ‖anchorFourierSum p _ - M * (P : ℂ) * laplace t‖ ≤ E * 2.14 * _
  rw [mul_assoc M, eqn, zero_sub, norm_neg, norm_mul, mul_comm (E * 2.14)]
  exact mul_le_mul (exponent_norm t) bG (norm_nonneg _) (by positivity)

private theorem normalize_arc_bound {p q : ℕ} (hp : 10^20 ≤ (p : ℝ)) (hq : 0 < q)
    {t : ℝ} (arc : |t| ≤ 2*Real.log p/q.totient) {A M V : ℂ}
    (b : ‖A - M*(p:ℂ)*V‖ ≤ (0.09*q.totient*√p*(Real.log p)^2)*2.14*(1+2*π*|t|)) :
    ‖A/(p:ℂ) - M*V‖ ≤ (Real.log p)^2/(4*√p)*(q.totient+13*Real.log p) := by
  let P : ℝ := p
  let f : ℝ := q.totient
  let L : ℝ := log P
  have pp : 0 < P := lt_of_lt_of_le (by norm_num) hp
  have fpos : 0 < f := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have lpos : 0 ≤ L := le_trans (by norm_num) (log_bridge_range hp)
  have pc : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mp pp).ne'
  have normeq : ‖A/(p:ℂ) - M * V‖ = ‖A - M*(p:ℂ)*V‖ / P := by
    have e : A/(p:ℂ) - M * V = (A - M*(p:ℂ)*V)/(p:ℂ) := by field_simp
    rw [e, norm_div]
    simp [P]
  have angle : f * (1+2*π*|t|) ≤ f + 13*L := by
    have h := (le_div_iff₀ fpos).mp arc
    have pi13 : 4*π ≤ (13:ℝ) := by linarith only [pi_lt_d2]
    nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*π),
      mul_le_mul_of_nonneg_right pi13 lpos]
  have coef : (0.09 * 2.14) * (f * (1+2*π*|t|)) ≤ (1/4) * (f + 13*L) := by
    exact mul_le_mul (by norm_num) angle (by positivity) (by norm_num)
  change ‖A/(p:ℂ) - M * V‖ ≤ L^2/(4*√P) * (f+13*L)
  rw [normeq, div_le_iff₀ pp]
  apply b.trans
  have root : 0 < √P := sqrt_pos.mpr pp
  calc
    _ = (√P * L^2) * ((0.09 * 2.14) * (f * (1+2*π*|t|))) := by dsimp [P,L,f]; ring
    _ ≤ (√P * L^2) * ((1/4) * (f + 13*L)) := mul_le_mul_of_nonneg_left coef (by positivity)
    _ = _ := by field_simp [root.ne']; ring_nf; rw [sq_sqrt pp.le]; ring

theorem rational_laplace_arc_discrepancy (gm : PrefixGMInput) (grh : PrefixGRH)
    {p q h : ℕ} (hp : 10^20 ≤ (p : ℝ)) (hq : 0 < q) (hc : h.Coprime q)
    (cut : (q : ℝ) ≤ 1.1 * (Real.log p)^2) {t : ℝ}
    (arc : |t| ≤ 2*Real.log p/q.totient) :
    ‖anchorFourierSum p (((h/q + t/p : ℝ) : AddCircle (1:ℝ))) / (p:ℂ) -
      (((moebius q : ℤ) : ℂ) / q.totient) * laplace t‖ ≤
      (Real.log p)^2 / (4*√p) * (q.totient + 13*Real.log p) := by
  exact normalize_arc_bound hp hq arc (rational_laplace_discrepancy gm grh hp hq hc cut t)

theorem rational_major_arc_discrepancies (gm : PrefixGMInput) (grh : PrefixGRH)
    {p q h : ℕ} (hp : 10^20 ≤ (p : ℝ)) (hq : 0 < q) (hc : h.Coprime q)
    (cut : (q : ℝ) ≤ 1.1 * (Real.log p)^2) {t : ℝ}
    (arc : |t| ≤ 2*Real.log p/q.totient) :
    let α : AddCircle (1:ℝ) := ((h/q + t/p : ℝ) : AddCircle (1:ℝ))
    let M := ((moebius q : ℤ) : ℂ) / q.totient
    let δ := (Real.log p)^2/(4*√p)*(q.totient+13*Real.log p)
    ‖sharpFourierSum p α / (p:ℂ) - M*box t‖ ≤ δ ∧
      ‖anchorFourierSum p α / (p:ℂ) - M*laplace t‖ ≤ δ := by
  intro α M δ
  refine ⟨normalize_arc_bound hp hq arc ?_, rational_laplace_arc_discrepancy gm grh hp hq hc cut arc⟩
  have sharp := rational_box_discrepancy gm grh hp hq hc cut t
  rw [Nat.floor_natCast] at sharp
  have term (n : ℕ) :
      Complex.exp ((2 * ((π*t : ℝ) : ℂ) * Complex.I) * ((n / (p:ℝ) : ℝ) : ℂ)) *
        ((vonMangoldt n : ℂ) * prefixPhase q h n) = (vonMangoldt n : ℂ) * fourier (n : ℤ) α := by
    dsimp only [α]
    rw [fourier_coe_apply, prefixPhase, mul_left_comm, ← Complex.exp_add]
    push_cast
    apply congrArg (fun z : ℂ => (vonMangoldt n : ℂ) * z)
    apply congrArg Complex.exp
    ring
  simp_rw [term] at sharp
  apply sharp.trans
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by norm_num)) (by positivity)

end
end PrimeRelations.SignedBridge
end

section
namespace PrimeRelations

open Finset Submodule
open scoped Classical

noncomputable def unresolved (m : ℕ) : Finset ℕ := by
  classical
  exact (support m).filter (fun p => 7 ≤ p ∧ ¬ witnessed (support p) p)

theorem rank_defect_le_unresolved (m : ℕ) :
    ((rest (support m)).card : Cardinal) ≤ Module.rank ℤ (lattice (support m)) +
      ((unresolved m).card : Cardinal) := by
  classical
  let S := support m
  let B := (unresolved m).image pivot
  let N := span ℤ (B : Set Vec)
  let L := lattice S ⊔ N
  have has (p : ℕ) : p ∈ S → pivot p ∈ L := by
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro hp
      obtain ⟨hb,pp,op⟩ := mem_filter.mp hp
      obtain ⟨h3,hM⟩ := mem_Icc.mp hb
      by_cases lo : p < 7
      · obtain ⟨k,hk⟩ := op
        have : p=3 ∨ p=5 := by omega
        rcases this with rfl | rfl <;> norm_num [pivot,index]
      by_cases bad : ¬ witnessed (support p) p
      · have member : p ∈ unresolved m := mem_filter.mpr ⟨hp,by omega,bad⟩
        have hb : pivot p ∈ N := subset_span (mem_image_of_mem pivot member : pivot p ∈ B)
        exact (le_sup_right : N ≤ L) hb
      obtain ⟨a,ha,b,hb,c,hc,hap,hbp,hcp,he⟩ := not_not.mp bad
      have rowL : row p a b c ∈ lattice S := subset_span
        ⟨p,a,b,c,hp,support_mono hM ha,support_mono hM hb,support_mono hM hc,he,rfl⟩
      have er : pivot p = row p a b c + pivot b + pivot c - pivot a := by
        rw [row_as_pivots op (mem_filter.mp ha).2.2 (mem_filter.mp hb).2.2 (mem_filter.mp hc).2.2 he]
        abel
      rw [er]
      exact L.sub_mem (L.add_mem (L.add_mem ((le_sup_left : lattice S ≤ L) rowL)
        (ih b hbp (support_mono hM hb))) (ih c hcp (support_mono hM hc))) (ih a hap (support_mono hM ha))
  have incl : model S ≤ L := by
    apply span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact has p.1 (mem_erase.mp (mem_erase.mp p.2).2).2
  have hB : B.card ≤ (unresolved m).card := card_image_le
  have cap : (B.card : Cardinal) ≤ ((unresolved m).card : Cardinal) := by exact_mod_cast hB
  rw [← model_rank S]
  exact (Submodule.rank_mono incl).trans ((Submodule.rank_add_le_rank_add_rank (lattice S) N).trans
    (add_le_add le_rfl ((rank_span_finset_le (R:=ℤ) B).trans cap)))

private theorem unresolved_mono {m n : ℕ} (h : m ≤ n) : unresolved m ⊆ unresolved n := by
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨support_mono h hp,hp'⟩

private theorem shell_size (k : ℕ) : (exceptional (2^k)).card ≤ 2*k := by
  by_cases h : 2 ≤ k
  · have ht : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) h
    have bound := exceptional_card_le ht
    have log2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
    push_cast at bound
    rw [Real.log_pow] at bound
    rw [show 2*((k:ℝ)*Real.log 2)/Real.log 2 = 2*k by field_simp] at bound
    exact_mod_cast bound
  · have sub : exceptional (2^k) ⊆ Icc 3 (2*2^k) := by
      intro p hp
      exact (mem_filter.mp (mem_filter.mp hp).1).1
    have bound := card_le_card sub
    have nodiv : k=0 ∨ k=1 := by omega
    rcases nodiv with rfl | rfl <;> simpa using bound

theorem unresolved_step (k : ℕ) :
    (unresolved (2^(k+1))).card ≤ (unresolved (2^k)).card + 2*k := by
  have sub : unresolved (2^(k+1)) ⊆ unresolved (2^k) ∪ exceptional (2^k) := by
      intro p hp
      obtain ⟨hs,h7,hn⟩ := mem_filter.mp hp
      obtain ⟨hm,pp,op⟩ := mem_filter.mp hs
      obtain ⟨h3,hM⟩ := mem_Icc.mp hm
      by_cases h : p ≤ 2^k
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h3,h⟩,pp,op⟩,h7,hn⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨by simpa [pow_succ,Nat.mul_comm] using hs,by omega,hn⟩)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_left (shell_size k) _)

theorem unresolved_pow_two (k : ℕ) : (unresolved (2^k)).card ≤ k^2 := by
  induction k with
  | zero =>
    have empty : support 1 = ∅ := by simp [support]
    simp [unresolved,empty]
  | succ k ih =>
    have bound := unresolved_step k
    nlinarith

theorem effective_rank_defect {m k : ℕ} (hm : m ≤ 2^k) :
    ((rest (support m)).card : Cardinal) ≤ Module.rank ℤ (lattice (support m)) + (k^2 : ℕ) := by
  have bound := (card_le_card (unresolved_mono hm)).trans (unresolved_pow_two k)
  have cap : ((unresolved m).card : Cardinal) ≤ ((k^2 : ℕ) : Cardinal) := by exact_mod_cast bound
  exact (rank_defect_le_unresolved m).trans (add_le_add le_rfl cap)

end PrimeRelations
end

section
namespace PrimeRelations.Certificate

def modulus100 : ℕ := 0xcce3c7d6c0f418730ed656fd0b0ed388c0

def modulus10000 : ℕ := 0x4d9664994a8f9f324be1231dd4f96dc8976d474492835255de199f3eb79d12f6b0d871ffe5022baebff916e1e31662a3960ec169aaaab712ec36ea46a5b0bcd5788295b827c1899f74a173401360e72749d17afebad030f4962f52b613c562806589bc7b3cae4377baef8802e2d7515db0cd28c92881b180918f1c180d1fbf67e0361538bcc6d0f6de6d6fa0188ff587a2ac693e71f5fcd4400f5e63f25c47bba83ddc0bb0582f4e42dc5518e563e992ebcd44d73568d3d307c130c3fdfbe1ff76c34183bed7ec65a7f457596a25de102335c50c1efac434fde5cb9e31769ada60b222682e0c2fbfe1c2ceafb812778c65db00ec044cbb091cd31352868f118ab3e09897491bbef1e83ea95a73bbbbb2ed92f375cc1f40f91da44a9631a1fbee20a002405feff8c1e32990aec0a1729f5a01ce00005bcf200dd09eac0377e3c6aa032f32349ad45fcf9c8c2b4f5999229c70621d7f3de514677b40d7fe84de9d94cd6dc18395facfbd77dc65fbf902435cfc8b989de732396b7b9677fbf686a56de9ce7dd8f2d7be80854c3e22315d2302b66f4aca9a112492b0d358823411bf8560837b17e5518b0df52b971f418571129dcf25810f3d788500cd6afe3c419fac276efd98215a1d24fcb38254f152d5fa2c352812d809f4fce220f6b0d783bb006fc5967a7d1918e6b537d715344974440dfeaa4c36e2209fa55f44d2c06ba76a6acba4f7441f5663d394260f6f9818954a7cbdff730a49430bd77608cbb6e95fecf4638beee30ef17adbe07dd6c2d2944e9144af7f116c143d14d6a7c0660524a427eb69d6199dd1ad6d46760d0e8e53cc5d721f49c0b27d3366a528fcf50d0f239719466ca13340958ad0994393973d09c4c41c4b85bb9173423997ae822cef85efb961c4e54b4f88eb660b0ed74b618f18586e068c6c914df35a9b6290bfd0551b696421a01e51cf1de13322aa273fb8a1499f40ca3dc2ffe81e9ee49c13e8f5f412ad460daaa91946e121e91f4b2152bc12c12215adcc1fdef4ac3fce332a5173ed69e9eea737e31ef52cc1c2814c3abd5d5c62a0eaf25c9d8146cb2251f6e41f77350dcd5399df3a87d17f5561bb5d83ffb6d58736f5dc668a6e905e520bb69d4f9bbe4de51879336fd4ee87de6927a4bb9ea48dc5656f5b73db9ab8c6d1737d78a35c940fdd019e1cf09ba00ecb842afc6cc685c229d5ba4150031eba08a0853ee8dc8c366e6c2acc1be18fbcc12085750586708e5efecf547a549da70556638ba2c025197100cdb50229429512e8212776e86df6edc4f8264406ebf5a6c86bc4d58dd01ed39f1fe04f81498416cef9cb6bff93f1fc11c67b67578d24fa7205eb1a59a103c8205eb59f76aed9fc4a96334448e692b96afff7f5c2575e5176c4b682b5b21696d0bb5a50f5d327ab29f66aad0036aa8d5d4db2cbbdee86b07e4a3c8d79170ceba9797d2db7d6e826aa8685a391b0256c856ed1306fed6a23cfb3306c075f8a2a1b68cef8d081a6bacc10367922ae77a59ba7577935a3753e6025054f598d605f12e449b2bb5b5cd53c3e4dda2f492cbc09641151be47bcc0046555cf3d48b3b201d394ef714f15406969d0653c0a1dd6cf246c1287a9e97461975bf7d0052174248f2bd243ef2e5a757d463597578f0a2dd03a0e68a9e9b43da75b45d58f075a2eaa3781e1fb6d5c0896f841759158feb15c85e5e65767c1409f030baff93565d31ea3c896f40a01636035853149070688ec1e7832cd37d8868fc98d6018bbd13e6091140d142e23019351d5fb3d14cf6320948f7003ac4e92a9d5668dc2fef6a0d3585e0371e0fb19d6e78ce321debe1031a701a01f754f8b965e204564835c15dda6fb0e26e50ce87b439e59580fe0514e0f9164011ae43c81ab53b0e52c9d06d97dbc420c6efd3c0f0df34a029cf3ef764c76a5404595708167c4c9f664746d59323eb207d656e38e9b797dc3d2ad4f281c2a297f554e3c190fb54ea516a5bbe01aca0bebaf9362f0aad9ad5724eb27054295b3bc69028a4ec4e44fa087650976ac7454e50617705270744ba29843e273c03257ffcd8035955b7e2eb9aa35544e026cf05b2c18ed1027c268558e5ce3e99abd04ce832800e40129a8b8f3887ab7e151bbcedc6743b56d906138fdbc46c92659222f06b8e07fd32ea05e57d4af462eb482bc6722bde5630f1e10f897a5d5c880cbbbddedf0b0ae95e412dded8fe3a5baef1920a3354298a0f800d7ae261363454ffbe07c27672dfc7beecd7a05e716b70a3eb97327064841b7b485bbc57f54a83bcf1b383717d84320941bff9b7a9a7247e2103b79cf617d80337667f1f8f46368ae488d76ccfa0dc76dce39cc51ee4f2ede5eb3e5a1b542dc5ea4a98cd6c9b7bec58a72852b040fd2498f69717d469d0c06ffba930e6fbe96b1819be2d985d453bc759d5095f754572d23aaee41087c0a1e8c1a7f56c0168049ed735a4260c708135fff6b58c3cfeb724ff97d03fe10480609b314072b39ce890c5a62dfa504069fac3b70e1ffa01699478717b8792000

def testPrime := primeCheck modulus100 modulus10000

end PrimeRelations.Certificate
end

section
namespace PrimeRelations.Certificate

private theorem part16384 : Covers (small testPrime) 16384 16448 :=
  checked _ 16384 64 0x443b0340b0d4070142f04c110a40d02c2f01c050741f0741707c13044130340b03407014070140b01c050141f0741d07c1705c13044110340b02c070140501c0502c1301c0503407014070140b07c07 (by decide +kernel)

private theorem part16448 : Covers (small testPrime) 16448 16512 :=
  checked _ 16448 64 0x4c070140d02c1701c050441f0340b094070141301c050340701407014110340b02c070140507c0d02c4f01c0504c110440d02c0b01c050141f01c0504c1105c0d02c1101c0502c07014050ac171ac13 (by decide +kernel)

private theorem part16512 : Covers (small testPrime) 16512 16576 :=
  checked _ 16512 64 0x2c07014050f41f0744907c1710c130442b0340b094070141f01c050ac0701413044170340b044070140b04c070140d02c0b01c050142504c1104c0d02c0d01c0501c0505c0d02c1101c0502c4301c05 (by decide +kernel)

private theorem part16576 : Covers (small testPrime) 16576 16640 :=
  checked _ 16576 64 0xa4530943b1641f074470f417164130443b0340b0d4070142f094170a4130442f0340b07407014170340b044070140b03407014070140b04c070140d02c0b01c050141f04c1119c0d02c1301c050340b (by decide +kernel)

private theorem part16640 : Covers (small testPrime) 16640 16704 :=
  checked _ 16640 64 0x1c050d4070141d0340b05c07014110ac0d02c2501c0507c130441f0340b04c070140d01c0501c0501407014110340b02c070140507c0d02c2501c0504c070140d02c1701c050440d02c0b01c050142b (by decide +kernel)

private theorem part16704 : Covers (small testPrime) 16704 16768 :=
  checked _ 16704 64 0x2c0d01c0501c0502c2501c0507c130441f0340b04c070140d02c1701c05044070140b04c070140d02c1101c0502c0d01c0501c050bc1f074290ac1711c130441d0340b05c070141104c0d02c0d01c05 (by decide +kernel)

private theorem part16768 : Covers (small testPrime) 16768 16832 :=
  checked _ 16768 64 0x7c1707c130442b0340b04c070140d01c0501c0502c1301c0503407014070140501c050440d02c0b01c050140d02c0b01c050140d01c0501c0502c1f01c050ac07014130441d0340b05c070141104c0d (by decide +kernel)

private theorem part16832 : Covers (small testPrime) 16832 16896 :=
  checked _ 16832 64 0x7c070142504c1104c0d02c0d01c0501c050140d02c1101c0502c07014050340b194070141d04c1105c0d02c1101c0502c1301c050340b11c070143b10c170d4130442f0340b0a407014290ac1f07425 (by decide +kernel)

private theorem part16896 : Covers (small testPrime) 16896 16960 :=
  checked _ 16896 64 0x14250340b07c070142b04c1104c0d02c0d01c0501c0507413044170340b044070140b0ac070142501c0507c070142b05c1704c110440d02c0b01c0501413044110340b02c07014050ac0d02c2501c05 (by decide +kernel)

private theorem part16960 : Covers (small testPrime) 16960 17024 :=
  checked _ 16960 64 0x44170340b044070140b01c05014250340b07c070143d05c6b04c1111c0d02c5301c050ec1f0743507c170bc13044290340b0d4070141d01c0505c1f04c1104c0d02c0d01c0501c05044070140b0ac07 (by decide +kernel)

private theorem part17024 : Covers (small testPrime) 17024 17088 :=
  checked _ 17024 64 0x340b05c07014110340b02c07014050340b074070141701c050440d02c0b01c05014070146b10c3d0ec3d0ec35124350bc430ac290ac252b42507c1d07c1d05c2b04c1104c0d02c0d01c0501c0507413 (by decide +kernel)

private theorem part17088 : Covers (small testPrime) 17088 17152 :=
  checked _ 17088 64 0x2c070140501c050441f0340b04c070140d02c1701c05044070140b01c050141f01c050ac170a4130441d0340b05c070141104c0d02c0d01c0501c050141f07435094170bc13044290340b20c070141d (by decide +kernel)

private theorem part17152 : Covers (small testPrime) 17152 17216 :=
  checked _ 17152 64 0x2c1101c0502c3d01c050ac13044250340b07c070142505c2904c110740d02c1701c050440d02c0b01c050141301c050340b05c070141113c0d02c1301c050340b044070140b07c070141301c050340b (by decide +kernel)

private theorem part17216 : Covers (small testPrime) 17216 17280 :=
  checked _ 17216 64 0x4c110d40d02c2f01c050a4070142f01c0507413044170340b044070140b01c050140d02c0b01c05014130340b0340701407014110340b02c07014050ac0d02c2501c0507c13044490340b04c070140d (by decide +kernel)

private theorem part17280 : Covers (small testPrime) 17280 17344 :=
  checked _ 17280 64 0x44070140b094070141f01c051240701413044110340b02c07014050f4130442b0340b094070141f04c110940d02c1301c050340701407014110340b02c07014050ac07014250a44707c1d1641f05c3b (by decide +kernel)

private theorem part17344 : Covers (small testPrime) 17344 17408 :=
  checked _ 17344 64 0x14290340b0d4070141d0f42b05c2b04c110940d02c1f01c0509413044130340b0340701407014050340b044070140b04c070140d02c1101c0502c2501c0507c130441f0340b04c070140d02c1701c05 (by decide +kernel)

private theorem part17408 : Covers (small testPrime) 17408 17472 :=
  checked _ 17408 64 0x340b07407014170ac13044250340b07c070144901c0504c110740d02c1701c050444f0340b0ac070142501c0507c070141f05c1704c110440d02c0b01c050140701405094170ec13044350340b0bc07 (by decide +kernel)

private theorem part17472 : Covers (small testPrime) 17472 17536 :=
  checked _ 17472 64 0x2c1301c050340b044070140b01c050141f0741710c13044130340b03407014070146b0ac290ec250d43507c1d0bc2b05c2904c110bc0d02c1d01c0505c13044110340b02c070140510c0d02c1301c05 (by decide +kernel)

private theorem part17536 : Covers (small testPrime) 17536 17600 :=
  checked _ 17536 64 0x1c051841f0746d094170ac13044250340b07c07014430340b04c070140d01c0501c0502c2b01c050940d02c1f01c050ac0d02c1301c0503407014070140b04c070140d02c1101c0502c070140507c0d (by decide +kernel)

private theorem part17600 : Covers (small testPrime) 17600 17664 :=
  checked _ 17600 64 0x3407014070142f01c05074070141707c130444f0340b04c070140d02c0b01c050141f0340b04c070140d02c6b01c050ec070143507c170bc13044290340b14c070141d01c0505c4904c1110c0d02c3d (by decide +kernel)

private theorem part17664 : Covers (small testPrime) 17664 17728 :=
  checked _ 17664 64 0x440d02c0b01c050140d02c1701c05044130340b03407014070141d0340b05c070141101c0502c4f01c050ac0d02c2501c0507c130443d0340b04c070140d02c1701c050441f0340b07c07014130340b (by decide +kernel)

private theorem part17728 : Covers (small testPrime) 17728 17792 :=
  checked _ 17728 64 0x4c1104c0d02c0d01c0501c050742507c1707c130441f0340b04c070140d01c0501c05014070141701c050440d02c0b01c05014130443b0340b0d4070142f07c1d0a42505c3b04c110740d02c1701c05 (by decide +kernel)

private theorem part17792 : Covers (small testPrime) 17792 17856 :=
  checked _ 17792 64 0xac291c4250a46b07c1d1941f05c6504c111640d02c5301c0514c070144713c3511c490bc3b0ac290d4250ec2f07c1d0a44905c2904c110740d02c1701c05044610340b04c070140d01c0501c050143d (by decide +kernel)

private theorem part17856 : Covers (small testPrime) 17856 17920 :=
  checked _ 17856 64 0x2c070140507c070141f05c1d04c1105c0d02c1101c0502c070140501c0507443094170f4130446d0340b19c070142b0340b094070141f01c0513c0701413044110340b02c07014050f43520c6d0bc83 (by decide +kernel)

private theorem part17920 : Covers (small testPrime) 17920 17984 :=
  checked _ 17920 64 0x1c050f4070142b0340b094070141f04c110940d02c1301c050340b0d4070141d0340b05c07014110340b02c070140507c130441f0340b04c070140d02c2901c050a4070141d0340b05c07014110340b (by decide +kernel)

private theorem part17984 : Covers (small testPrime) 17984 18048 :=
  checked _ 17984 64 0x1c050441f0340b04c070140d02c4701c050ec070143501c050bc4f05c2904c110a40d02c1d01c0505c1f04c1104c0d02c0d01c0501c05014070140b07c070141301c050340b05c070141101c0502c43 (by decide +kernel)

private theorem part18048 : Covers (small testPrime) 18048 18112 :=
  checked _ 18048 64 0x5c0d02c1101c0502c1f01c050f413044130340b03407014070141d0944f05c1f04c1110c0d02c1301c050340b05c07014110ac0d02c2501c0507c070142505c1704c110440d02c0b01c050140d02c17 (by decide +kernel)

private theorem part18112 : Covers (small testPrime) 18112 18176 :=
  checked _ 18112 64 0x1c050340b02c070140507c170a413044290340b074070141701c05044070140b07c070143d01c0504c1105c0d02c1101c0502c2501c0507c07014250340b04c070140d02c2901c050d40d02c1d01c05 (by decide +kernel)

private theorem part18176 : Covers (small testPrime) 18176 18240 :=
  checked _ 18176 64 0x4c070140d01c0501c050140d02c5301c0511c070144704c110ec0d02c3501c050bc3d0ac291b4250a44f07c1d0ac1f05c2504c1107c0d02c4f01c0504c070140d02c1d01c0505c1f04c110f40d02c13 (by decide +kernel)

private theorem part18240 : Covers (small testPrime) 18240 18304 :=
  checked _ 18240 64 0x44070140b09407014130340b0340701407014170340b044070140b03407014070140b04c070140d02c1701c050440d02c0b01c05014070141d07c1d05c3d04c1104c0d02c0d01c0501c05044250340b (by decide +kernel)

private theorem part18304 : Covers (small testPrime) 18304 18368 :=
  checked _ 18304 64 0x141d04c1105c0d02c1101c0502c0d01c0501c050740d02c1701c05044070140b1b4070142b01c05094070141f04c1107c0d02c1301c050340b05c070141101c0502c1f01c050f41707413044170340b (by decide +kernel)

private theorem part18368 : Covers (small testPrime) 18368 18432 :=
  checked _ 18368 64 0x13c0d02c1301c050340b05c07014110f40d02c3d01c050ac0d02c2501c0507c0d02c1f01c0504c110440d02c0b01c05014070140b01c050142b0340b094070141f01c050ac0d02c1301c050340b11c07 (by decide +kernel)

private theorem part18432 : Covers (small testPrime) 18432 18496 :=
  checked _ 18432 64 0xd4130442f0340b0a4070143501c050741f0741709413044130340b0340701407014110340b02c070140503407014070141701c050440d02c0b01c050141f0340b04c070140d02c1d01c0505c0701411 (by decide +kernel)

private theorem part18496 : Covers (small testPrime) 18496 18560 :=
  checked _ 18496 64 0x141d01c0505c1f04c111240d02c1301c050340b0bc070141d07c1d05c2b04c1104c0d02c0d01c0501c0502c1301c050340b074070141704c110440d02c0b01c050141301c050340b14c070143b01c05 (by decide +kernel)

private theorem part18560 : Covers (small testPrime) 18560 18624 :=
  checked _ 18560 64 0x340b07407014170ac13044250340b07c070142501c0504c110440d02c0b01c050140d02c1101c0502c1301c050340b0a407014710340b0740701417094130441f0340b07c0701413044290340b11c07 (by decide +kernel)

private theorem part18624 : Covers (small testPrime) 18624 18688 :=
  checked _ 18624 64 0x140d02c1101c0502c070140501c0505c13044110340b02c070140504c1105c0d02c1101c0502c0d01c0501c050142507c1d07c1d05c6104c1104c0d02c0d01c0501c0505c1f04c1110c0d02c1301c05 (by decide +kernel)

private theorem part18688 : Covers (small testPrime) 18688 18752 :=
  checked _ 18688 64 0x141101c0502c0d01c0501c050740701417094130441f0340b07c0701413044350340b0bc070142901c050bc130441d0340b05c07014110f40d02c3d01c050ac0d02c2501c0507c130441f0340b04c07 (by decide +kernel)

private theorem part18752 : Covers (small testPrime) 18752 18816 :=
  checked _ 18752 64 0x1c050442b0340b094070141f0340b0940701413044110340b02c07014050340b044070140b01c05014070141701c050440d02c0b01c050140d02c1101c0502c1f01c0507c0d02c1301c050340701407 (by decide +kernel)

private theorem part18816 : Covers (small testPrime) 18816 18880 :=
  checked _ 18816 64 0x25413044470340b1ac070143b07c1d0d42b05c2f04c110a40d02c5301c0507413044170340b044070140b01c050141f0742907c170a4130441d0340b05c070141101c0502c4301c0504c070140d02c17 (by decide +kernel)

private theorem part18880 : Covers (small testPrime) 18880 18944 :=
  checked _ 18880 64 0x1c050340b044070140b04c070140d02c1101c0502c1f01c050ac07014130442f0340b074070141704c110440d02c0b01c050141f0340b0f40701413044110340b02c0701405094531641f0745312417 (by decide +kernel)

private theorem part18944 : Covers (small testPrime) 18944 19008 :=
  checked _ 18944 64 0x340b05c070141104c0d02c0d01c0501c05014070141707c13044130340b03407014070143b01c050d4070142f1242b0a443094350ac1f074250ac1707c130442b0340b04c070140d02c1101c0502c13 (by decide +kernel)

private theorem part19008 : Covers (small testPrime) 19008 19072 :=
  checked _ 19008 64 0x14c1f0746b07c1711c13044890340b0ec070143501c050bc1f074290f4171ac130441d0340b05c070141107c0d02c1f01c0504c110740d02c1701c05044070140b094070141f074290ac170a4130441d (by decide +kernel)

private theorem part19072 : Covers (small testPrime) 19072 19136 :=
  checked _ 19072 64 0x1c050940d02c1f01c0510c1705c13044110340b02c07014050ac07014250340b07c070144904c1104c0d02c0d01c0501c0502c1f01c050ac070141301c050340b05c070141104c0d02c0d01c0501c05 (by decide +kernel)

private theorem part19136 : Covers (small testPrime) 19136 19200 :=
  checked _ 19136 64 0x7c0d02c1f01c0504c110a40d02c3501c0507407014170ac13044250340b07c070142504c1104c0d02c0d01c0501c050140d01c0501c05044130340b03407014070141d0340b05c070141101c0502c2b (by decide +kernel)

private theorem part19200 : Covers (small testPrime) 19200 19264 :=
  checked _ 19200 64 0x14c4907c1d10c4305c3d04c1110c0d02c3d01c050ac290a4250942907c1d0742505c1704c110440d02c0b01c050140d01c0501c0501413044350340b0bc07014290f4251946107c1d0ac2905c2504c11 (by decide +kernel)

private theorem part19264 : Covers (small testPrime) 19264 19328 :=
  checked _ 19264 64 0x2c0b01c050142b0340b04c070140d02c1d01c0505c13044110340b02c070140504c070140d02c2901c050742505c1704c110440d02c0b01c050140d01c0501c05044610340b19c07014610ac2913c25 (by decide +kernel)

private theorem part19328 : Covers (small testPrime) 19328 19392 :=
  checked _ 19328 64 0xac0701413044350340b074070141704c110440d02c0b01c050140d02c1101c0502c1f01c0504c070140d02c0b01c05014070140b07c070141f01c0504c1105c0d02c1101c0502c070140504c110440d (by decide +kernel)

private theorem part19392 : Covers (small testPrime) 19392 19456 :=
  checked _ 19392 64 0x44430340b0f407014430340b0f4070142b04c110940d02c1f01c05094070141301c050340b1c407014470340b194070143b01c050d40d02c2f01c050a413044470340b07407014170340b044070140b (by decide +kernel)

private theorem part19456 : Covers (small testPrime) 19456 19520 :=
  checked _ 19456 64 0x140510c13044130340b03407014070141d0ac2905c2504c1107c0d02c1f01c0504c110ec0d02c3501c050bc07014290340b0bc070141d01c0505c1f04c1107c0d02c1301c050340b02c070140501c05 (by decide +kernel)

private theorem part19520 : Covers (small testPrime) 19520 19584 :=
  checked _ 19520 64 0x340b02c070140501c050a413044290340b074070141701c050441f0340b07c070141301c0503407014070141101c0502c1301c050340b0a407014290941f0741f0741718413044130340b0340701407 (by decide +kernel)

private theorem part19584 : Covers (small testPrime) 19584 19648 :=
  checked _ 19584 64 0x2c3d01c0510c2b0a43d0942f0ac1f074250941707c13044250340b04c070140d02c0b01c050140d01c0501c050140d02c1101c0502c1301c050340b044070140b04c070140d02c1d01c0505c1304411 (by decide +kernel)

private theorem part19648 : Covers (small testPrime) 19648 19712 :=
  checked _ 19648 64 0x340b04c070140d02c2f01c050740d02c1701c050441f0340b04c070140d02c0b01c05014070140b10c0701413044110340b02c070140507c13044250340b04c070140d01c0501c0505c0d02c1101c05 (by decide +kernel)

private theorem part19712 : Covers (small testPrime) 19712 19776 :=
  checked _ 19712 64 0x4c070140d02c1d01c0505c1f04c110940d02c1301c050340b02c07014050340701407014290f4250d42b07c1d0942b05c1f04c110940d02c1301c050340b044070140b03407014070141707c1304425 (by decide +kernel)

private theorem part19776 : Covers (small testPrime) 19776 19840 :=
  checked _ 19776 64 0x44070140b03407014070140b094070141f074590941707413044170340b044070140b0340701407014290340b0bc070141d10c2505c3d04c111840d02c4f01c050ac0d02c2501c0507c07014430340b (by decide +kernel)

private theorem part19840 : Covers (small testPrime) 19840 19904 :=
  checked _ 19840 64 0x44170340b044070140b07c070143d0340b04c070140d02c1101c0502c2501c0507c0d02c1f01c0504c110740d02c1701c05044070140b04c070140d02c2f01c050a4070142f0941707413044170340b (by decide +kernel)

private theorem part19904 : Covers (small testPrime) 19904 19968 :=
  checked _ 19904 64 0x1c0502c2501c0507c1d0a42b05c3504c110740d02c1701c05044130340b03407014070141101c0502c1f01c0507c070141301c050340b044070140b01c050140d02c0b01c050141f01c051841707413 (by decide +kernel)

private theorem part19968 : Covers (small testPrime) 19968 20032 :=
  checked _ 19968 64 0xa4070141d1fc1705c13044110340b02c070140507c070146104c1104c0d02c0d01c0501c0505c1f04c1110c0d02c1301c0503407014070140b0ac070142504c1107c0d02c3d01c0504c1105c0d02c11 (by decide +kernel)

private theorem part20032 : Covers (small testPrime) 20032 20096 :=
  checked _ 20032 64 0x1c0501c0505c0d02c1101c0502c4301c0504c070140d02c0b01c050141f05c1704c110440d02c0b01c0501407014590340b14c07014530340b11c070144701c050ec070143513c170bc13044290340b (by decide +kernel)

private theorem part20096 : Covers (small testPrime) 20096 20160 :=
  checked _ 20096 64 0x184250a46d07c1d13c1f05c4904c1110c0d02c3d01c050f4070144901c050ac2505c2504c1107c0d02c1f01c0504c0d02c0d01c0501c050bc070142904c110ec0d02c1d01c0505c2504c1104c0d02c0d (by decide +kernel)

private theorem part20160 : Covers (small testPrime) 20160 20224 :=
  checked _ 20160 64 0x5c1f04c1104c0d02c0d01c0501c0501407014530943d0ec1f074350f4170bc13044290340b0d4070141d07c1d05c1f04c1104c0d02c0d01c0501c05044070140b22c070146d0f43519c3d0bc610ac29 (by decide +kernel)

private theorem part20224 : Covers (small testPrime) 20224 20288 :=
  checked _ 20224 64 0x1c05094130441f0340b09407014130441d0340b05c07014110340b02c07014050340b07407014170340b044070140b094070141301c050340701407014350340b0bc07014290340b0a4070141d07c1d (by decide +kernel)

private theorem part20288 : Covers (small testPrime) 20288 20352 :=
  checked _ 20288 64 0x340b02c070140501c050ec430d4350f42f0bc2b0a429094251641f0741d0941705c13044110340b02c07014050340b0d4070142f04c110a40d02c2901c050740d02c1701c05044070140b0f4070142b (by decide +kernel)

private theorem part20352 : Covers (small testPrime) 20352 20416 :=
  checked _ 20352 64 0x2c1301c0503407014070143b01c050740d02c1701c050441f0340b0940701413044170340b044070140b03407014070140b0f4070143d0340b1b4070142b07c1d0942505c1f04c1107c0d02c1301c05 (by decide +kernel)

private theorem part20416 : Covers (small testPrime) 20416 20480 :=
  checked _ 20416 64 0x1c0507c0d02c1301c050340b194070143b01c050d4070142f07c170a413044470340b074070141701c05044130340b03407014070141d0340b05c070141104c0d02c0d01c0501c050141f01c0507c0d (by decide +kernel)

theorem coverR20Small4 : Covers (small testPrime) 16384 20480 :=
  (join (join (join (join (join (join part16384 part16448) (join part16512 part16576)) (join (join part16640 part16704) (join part16768 part16832))) (join (join (join part16896 part16960) (join part17024 part17088)) (join (join part17152 part17216) (join part17280 part17344)))) (join (join (join (join part17408 part17472) (join part17536 part17600)) (join (join part17664 part17728) (join part17792 part17856))) (join (join (join part17920 part17984) (join part18048 part18112)) (join (join part18176 part18240) (join part18304 part18368))))) (join (join (join (join (join part18432 part18496) (join part18560 part18624)) (join (join part18688 part18752) (join part18816 part18880))) (join (join (join part18944 part19008) (join part19072 part19136)) (join (join part19200 part19264) (join part19328 part19392)))) (join (join (join (join part19456 part19520) (join part19584 part19648)) (join (join part19712 part19776) (join part19840 part19904))) (join (join (join part19968 part20032) (join part20096 part20160)) (join (join part20224 part20288) (join part20352 part20416))))))

end PrimeRelations.Certificate
end

section
namespace PrimeRelations.Certificate

private theorem part12288 : Covers (small testPrime) 12288 12352 :=
  checked _ 12288 64 0x740d02c1701c05044070140b0f4070148b01c051b4070142b0340b094070141f0742f1b41707413044170340b044070140b0f4070144f0340b124070142b04c110940d02c1f01c0513c170a41304435 (by decide +kernel)

private theorem part12352 : Covers (small testPrime) 12352 12416 :=
  checked _ 12352 64 0x4c110940d02c1f01c0507c0d02c1301c050340b0a4070143501c050740d02c1701c05044130340b03407014070141107c0d02c3d01c0504c1111c0d02c3b01c050d42505c2f04c110a40d02c2901c05 (by decide +kernel)

private theorem part12416 : Covers (small testPrime) 12416 12480 :=
  checked _ 12416 64 0xf40d02c1301c050340b074070141709413044130340b0340701407014050340b1ac070143b04c110d40d02c2f01c050a40d02c8901c0507413044170340b044070140b03407014070141d01c0505c2b (by decide +kernel)

private theorem part12480 : Covers (small testPrime) 12480 12544 :=
  checked _ 12480 64 0x5c070141107c0d02c6701c0504c110a40d02c1d01c0505c4f04c1104c0d02c0d01c0501c050144304c110f40d02c2b01c050942505c1f04c110940d02c1301c050340b02c0701405034070140701411 (by decide +kernel)

private theorem part12544 : Covers (small testPrime) 12544 12608 :=
  checked _ 12544 64 0x143507c1d0bc1f05c2904c110a40d02c1d01c0505c07014110340b02c070140504c070140d02c2901c05074070141707c130441f0340b04c070140d01c0501c0505c070141113c0d02c1301c050340b (by decide +kernel)

private theorem part12608 : Covers (small testPrime) 12608 12672 :=
  checked _ 12608 64 0x3407014070142904c110740d02c1701c050440d02c0b01c0501407014050ac290bc250ac2907c1d0a42b05c1d04c1105c0d02c1101c0502c1301c0503407014070141101c0502c1301c050340b0ec07 (by decide +kernel)

private theorem part12672 : Covers (small testPrime) 12672 12736 :=
  checked _ 12672 64 0x2c070140504c070140d01c0501c05044070140b09407014130441d0340b05c07014110340b02c070140512413044430340b0ac070142504c1107c0d02c2b01c0504c070140d02c1101c0502c1301c05 (by decide +kernel)

private theorem part12736 : Covers (small testPrime) 12736 12800 :=
  checked _ 12736 64 0x14050ac0d02c1301c0503407014070140504c110d40d02c1d01c0505c6d04c1104c0d02c0d01c0501c05044430340b0f407014490d43510c2f0bc2b0a429094250a41f0741d0ac1705c13044110340b (by decide +kernel)

private theorem part12800 : Covers (small testPrime) 12800 12864 :=
  checked _ 12800 64 0x4c110740d02c1701c050443d0340b04c070140d02c1701c05044250340b07c070142b01c0504c070140d02c1701c05044130340b03407014070142901c050bc0d02c1d01c0505c0d02c1101c0502c07 (by decide +kernel)

private theorem part12864 : Covers (small testPrime) 12864 12928 :=
  checked _ 12864 64 0x440d02c0b01c050141f01c050ac170a413044290340b074070141704c110440d02c0b01c050141f01c050941707413044170340b044070140b03407014070141d0340b05c070141101c0502c6701c05 (by decide +kernel)

private theorem part12928 : Covers (small testPrime) 12928 12992 :=
  checked _ 12928 64 0x2c2f01c050a40d02c2f01c0507413044170340b044070140b03407014070140b01c050141f0340b0f4070141301c050340b05c070141107c0d02c1f01c0504c110a40d02c2901c05074070141704c11 (by decide +kernel)

private theorem part12992 : Covers (small testPrime) 12992 13056 :=
  checked _ 12992 64 0x1c05014070140b10c0701413044650340b11c070145307c1d0ec2505c3504c110bc0d02c2901c050d40d02c1d01c0505c0d02c1101c0502c0d01c0501c05044130340b03407014070140504c110d40d (by decide +kernel)

private theorem part13056 : Covers (small testPrime) 13056 13120 :=
  checked _ 13056 64 0x2c1301c050340b0bc070142904c110a40d02c1d01c0505c07014110ac0d02c2501c0507c070144301c0504c070140d02c1101c0502c2b01c050940d02c1f01c0507c1707413044170340b044070140b (by decide +kernel)

private theorem part13120 : Covers (small testPrime) 13120 13184 :=
  checked _ 13120 64 0x141113c0d02c1301c050340b044070140b07c070144f04c1104c0d02c0d01c0501c0502c4301c0504c0d02c0d01c0501c050741f0741709413044130340b0340701407014050340b02c07014050ac0d (by decide +kernel)

private theorem part13184 : Covers (small testPrime) 13184 13248 :=
  checked _ 13184 64 0x1c0502c1301c050340b074070141707c13044250340b04c070140d02c2901c050740d02c1701c05044070140b0f4070141301c050340b044070140b094070141f01c0513c07014130441d0340b05c07 (by decide +kernel)

private theorem part13248 : Covers (small testPrime) 13248 13312 :=
  checked _ 13248 64 0x144907c1d10c1f05c3d04c111240d02c4301c050ac070142504c1107c0d02c2b01c0504c0d02c0d01c0501c050bc13044290340b0bc070141d0ac2505c2504c1107c0d02c2b01c0504c0d02c0d01c05 (by decide +kernel)

private theorem part13312 : Covers (small testPrime) 13312 13376 :=
  checked _ 13312 64 0x5c1d04c1105c0d02c1101c0502c070140504c070140d01c0501c050140d02c0b01c050141301c050340701407014050940d02c1f01c0507c170a4130441d0340b05c070141101c0502c6701c0513c07 (by decide +kernel)

private theorem part13376 : Covers (small testPrime) 13376 13440 :=
  checked _ 13376 64 0x1c0501413044110340b02c070140507c0d02c1301c050340b0bc070141d01c0505c0d02c1101c0502c6d01c0513c0d02c4901c0510c130443d0340b0f4070144901c050ac13044250340b07c070141f (by decide +kernel)

private theorem part13440 : Covers (small testPrime) 13440 13504 :=
  checked _ 13440 64 0x143d04c110f40d02c2b01c05094070141f01c0507c1707413044170340b044070140b01c05014070141710c130443d0340b0ac070142501c0507c13044250340b04c070140d02c0b01c050140d02c0b (by decide +kernel)

private theorem part13504 : Covers (small testPrime) 13504 13568 :=
  checked _ 13504 64 0x44530340b074070141704c110440d02c0b01c05014070141d0340b05c070141104c0d02c0d01c0501c05044070140b01c0501413044290340b0a4070141d0340b05c07014111240d02c4301c050f407 (by decide +kernel)

private theorem part13568 : Covers (small testPrime) 13568 13632 :=
  checked _ 13568 64 0x340b074070141701c050440d02c0b01c050141f074291b4170a4130441d0340b05c070141119c0d02c4f01c0512407014430340b0f407014490944710c1f0742b0a417094130441f0340b0ac0701413 (by decide +kernel)

private theorem part13632 : Covers (small testPrime) 13632 13696 :=
  checked _ 13632 64 0x11c1f0747107c170ec13044350340b0bc070142901c0514c4f05c1d04c1105c0d02c1101c0502c3d01c050f41f0742b0a417094130441f0340b07c0701413044110340b02c070140501c050a40701453 (by decide +kernel)

private theorem part13696 : Covers (small testPrime) 13696 13760 :=
  checked _ 13696 64 0x4c110940d02c1f01c0507c1707413044170340b044070140b01c050144905c1d04c1105c0d02c1101c0502c1f01c050ac0d02c1301c0503407014070141704c110440d02c0b01c050140d02c6b01c05 (by decide +kernel)

private theorem part13760 : Covers (small testPrime) 13760 13824 :=
  checked _ 13760 64 0x12407014130441d0340b05c070141119c0d02c2b01c05094070141f0741d10c1705c13044110340b02c07014050ac1f074250941707c13044250340b04c070140d02c0b01c050140d02c0b01c050142b (by decide +kernel)

private theorem part13824 : Covers (small testPrime) 13824 13888 :=
  checked _ 13824 64 0x141301c050340701407014110340b02c070140503407014070140501c050bc2507c1d07c1d05c1f04c1104c0d02c0d01c0501c0502c070140504c110a40d02c1d01c0505c2b04c110940d02c1f01c05 (by decide +kernel)

private theorem part13888 : Covers (small testPrime) 13888 13952 :=
  checked _ 13888 64 0x2c1101c0502c1301c050340b0a4070143b0941f0741f0741712413044130340b03407014070141707c13044130340b03407014070141101c0502c1301c0503407014070140b01c050141f0340b09407 (by decide +kernel)

private theorem part13952 : Covers (small testPrime) 13952 14016 :=
  checked _ 13952 64 0x3407014070140b07c070143d04c1104c0d02c0d01c0501c050441f0340b07c07014130441d0340b05c070141101c0502c1301c050340701407014050ac1705c13044110340b02c070140504c1105c0d (by decide +kernel)

private theorem part14016 : Covers (small testPrime) 14016 14080 :=
  checked _ 14016 64 0x142b0340b094070141f07429094170bc130441d0340b05c07014110340b02c07014050340b02c07014050340b1c4070143b01c050d40d02c2f01c050a40d02c2f01c0507407014171b413044130340b (by decide +kernel)

private theorem part14080 : Covers (small testPrime) 14080 14144 :=
  checked _ 14080 64 0x1c050340701407014050f43b0bc490ac2910c250d42b07c1d0942b05c1f04c110ac0d02c1301c050340b044070140b04c070140d02c1d01c0505c13044110340b02c07014050f413044430340b0f407 (by decide +kernel)

private theorem part14144 : Covers (small testPrime) 14144 14208 :=
  checked _ 14144 64 0x340b02c070140504c070140d02c3501c050bc0701429094251941f0741d10c1705c13044110340b02c07014050ac1f074250941707c13044250340b04c070140d02c0b01c050140d02c1101c0502c13 (by decide +kernel)

private theorem part14208 : Covers (small testPrime) 14208 14272 :=
  checked _ 14208 64 0x140d01c0501c0505c3d04c1104c0d02c0d01c0501c05044250340b07c070144901c0504c110740d02c1701c050441f0340b0ac0701413044170340b044070140b04c070140d01c0501c0505c1304411 (by decide +kernel)

private theorem part14272 : Covers (small testPrime) 14272 14336 :=
  checked _ 14272 64 0x2c1101c0502c070140501c0502c1f01c0507c07014130340b03407014070140b01c05014130340b03407014070142f01c0507407014170340b044070140b01c05014250340b04c070140d02c0b01c05 (by decide +kernel)

private theorem part14336 : Covers (small testPrime) 14336 14400 :=
  checked _ 14336 64 0x4c0d02c0d01c0501c050a413044530340b07407014170340b044070140b01c050141f05c2f04c110a40d02c2901c0507407014170340b044070140b0ac070141301c050340b0bc070141d04c1105c0d (by decide +kernel)

private theorem part14400 : Covers (small testPrime) 14400 14464 :=
  checked _ 14400 64 0x3a4070141d01c0505c0d02c1101c0502c1f01c050941707413044170340b044070140b03407014070140b07c0701413044290340b0ec070141d01c0505c1f04c1104c0d02c0d01c0501c0505c0701411 (by decide +kernel)

private theorem part14464 : Covers (small testPrime) 14464 14528 :=
  checked _ 14464 64 0x141d0941f05c1f04c1107c0d02c1301c0503407014070140501c0502c6101c0513c1f074490ac1710c130443d0340b0f4070143d04c110ac0d02c2501c0507c0d02c1f01c0504c110bc0d02c2901c05 (by decide +kernel)

private theorem part14528 : Covers (small testPrime) 14528 14592 :=
  checked _ 14528 64 0x340b0a4070141d01c0505c070141107c0d02c1f01c0504c070140d02c1101c0502c070140507c070144305c3b04c110d40d02c2f01c050a42b05c4704c110740d02c1701c05044130340b0340701407 (by decide +kernel)

private theorem part14592 : Covers (small testPrime) 14592 14656 :=
  checked _ 14592 64 0x44070140b0ac070141301c050340b0d4070142f04c110a40d02c2f01c0507413044170340b044070140b07c07014250340b04c070140d02c1701c050440d02c0b01c050141301c050340b0bc0701429 (by decide +kernel)

private theorem part14656 : Covers (small testPrime) 14656 14720 :=
  checked _ 14656 64 0x141101c0502c2501c0507c07014250340b04c070140d02c0b01c050140d02c0b01c050140701417094130441f0340b0f40701413044170340b044070140b094070141f01c0510c0701413044170340b (by decide +kernel)

private theorem part14720 : Covers (small testPrime) 14720 14784 :=
  checked _ 14720 64 0x1c050142b07c1d0941f05c1f04c1113c0d02c1301c0503407014070141d1fc2b05c4f04c110ac0d02c2501c0507c130443d0340b04c070140d02c1d01c0505c1f04c1107c0d02c1301c050340b05c07 (by decide +kernel)

private theorem part14784 : Covers (small testPrime) 14784 14848 :=
  checked _ 14784 64 0xa4130441d0340b05c07014110340b02c070140507c070142505c1d04c1105c0d02c1101c0502c0d01c0501c050ec13044350340b0bc07014290340b0a4070141d0340b05c070141101c0502c0d01c05 (by decide +kernel)

private theorem part14848 : Covers (small testPrime) 14848 14912 :=
  checked _ 14848 64 0x340b10c07014130441d0340b05c07014110ac0d02c2501c0507c1d0746705c1704c110440d02c0b01c050144f01c051240d02c4301c050f413044430340b0f4070142b01c050942f0bc1f0742909417 (by decide +kernel)

private theorem part14912 : Covers (small testPrime) 14912 14976 :=
  checked _ 14912 64 0x340b074070141707c130443d0340b04c070140d01c0501c050a4250942907c1d0742b05c1704c110440d02c0b01c050141301c0503407014070141d0340b05c070141104c0d02c0d01c0501c050441f (by decide +kernel)

private theorem part14976 : Covers (small testPrime) 14976 15040 :=
  checked _ 14976 64 0x44490340b10c070143d0340b13c07014490340b0ac070142504c1107c0d02c4f01c0504c110440d02c0b01c050141f05c5304c1114c0d02c4701c0511c070143b094170d4130442f0340b0a40701429 (by decide +kernel)

private theorem part15040 : Covers (small testPrime) 15040 15104 :=
  checked _ 15040 64 0x140b07c070141301c050340b0ec070141d01c0505c0d02c1101c0502c1f01c0507c1705c13044110340b02c070140501c050441f0340b04c070140d01c0501c0505c070141101c0502c070140513c13 (by decide +kernel)

private theorem part15104 : Covers (small testPrime) 15104 15168 :=
  checked _ 15104 64 0x7c13044130340b03407014070141d01c0505c07014110940d02c1f01c050941705c13044110340b02c07014050340b11c070143b01c050d40d02c2f01c050a413044290340b07407014170340b04407 (by decide +kernel)

private theorem part15168 : Covers (small testPrime) 15168 15232 :=
  checked _ 15168 64 0x142b04c110940d02c1f01c050f413044130340b0340701407014290941714c130441d0340b05c07014110340b02c0701405124170a413044290340b07407014170f4130442b0340b094070141f01c05 (by decide +kernel)

private theorem part15232 : Covers (small testPrime) 15232 15296 :=
  checked _ 15232 64 0x1c0504c110d40d02c1d01c0505c13044110340b02c070140501c05044250340b04c070140d02c1d01c0505c0d02c1101c0502c7f01c0504c0d02c0d01c0501c050144305c1704c110440d02c0b01c05 (by decide +kernel)

private theorem part15296 : Covers (small testPrime) 15296 15360 :=
  checked _ 15296 64 0x7c0d02c1301c0503407014070141101c0502c2501c0507c0d02c2501c0504c070140d02c7101c0511c0d02c6501c050ec070143501c050bc07014291242511c4307c1d0ac2905c2504c1107c0d02c2b (by decide +kernel)

private theorem part15360 : Covers (small testPrime) 15360 15424 :=
  checked _ 15360 64 0x140d02c0b01c050140d02c1d01c0505c0d02c1101c0502c2501c0507c070142b05c1d04c1105c0d02c1101c0502c1301c050340b0ec070143501c050bc1f0742919c170a4130441d0340b05c0701411 (by decide +kernel)

private theorem part15424 : Covers (small testPrime) 15424 15488 :=
  checked _ 15424 64 0x1c0507c070142505c1d04c1105c0d02c1101c0502c0d01c0501c0507407014170f413044430340b0f4070142b04c110940d02c1f01c050940d02c1301c050340b02c07014050340b044070140b01c05 (by decide +kernel)

private theorem part15488 : Covers (small testPrime) 15488 15552 :=
  checked _ 15488 64 0x7c13044250340b04c070140d02c0b01c050140d02c3b01c050d4070142f0340b0a407014290340b074070141701c05044610340b13c070144901c0510c1f0743d07c1710c130443d0340b0ac0701425 (by decide +kernel)

private theorem part15552 : Covers (small testPrime) 15552 15616 :=
  checked _ 15552 64 0x44070140b03407014070141d07c1d05c1f04c1104c0d02c0d01c0501c0502c070140501c0507413044170340b044070140b01c05014070140b10c0701413044110340b02c07014050ac1f0742509417 (by decide +kernel)

private theorem part15616 : Covers (small testPrime) 15616 15680 :=
  checked _ 15616 64 0x2c1d01c0505c1f04c1104c0d02c0d01c0501c05044070140b01c05014490340b10c070142b07c1d0941f05c1f04c110ac0d02c1301c0503407014070140b04c070140d01c0501c050140d02c1701c05 (by decide +kernel)

private theorem part15680 : Covers (small testPrime) 15680 15744 :=
  checked _ 15680 64 0x1c0502c0d01c0501c0502c9701c0513c4911c4910c4710c3d0ec3d0ec350f4350bc6d0ac290ac250a42507c1d07c1d05c1f04c1104c0d02c0d01c0501c05014070140b07c070143d05c2904c110d40d (by decide +kernel)

private theorem part15744 : Covers (small testPrime) 15744 15808 :=
  checked _ 15744 64 0x444f0340b0ac070142501c0507c130441f0340b04c070140d02c2901c05074070141709413044130340b0340701407014050340b05c070141104c0d02c0d01c0501c050142505c1d04c1105c0d02c11 (by decide +kernel)

private theorem part15808 : Covers (small testPrime) 15808 15872 :=
  checked _ 15808 64 0x2c1701c050440d02c0b01c050140701405094170d4130442f0340b0a407014350340b074070141707c13044130340b03407014070141101c0502c1f01c0513c0701413044290340b07407014170f413 (by decide +kernel)

private theorem part15872 : Covers (small testPrime) 15872 15936 :=
  checked _ 15872 64 0x1c05044670340b04c070140d02c0b01c050144f07c1d1242b05c4304c110f40d02c6101c0513c130442b0340b094070141f01c0510c1705c13044110340b02c070140507c13044250340b04c070140d (by decide +kernel)

private theorem part15936 : Covers (small testPrime) 15936 16000 :=
  checked _ 15936 64 0x142b0340b04c070140d02c1101c0502c1301c050340b164070143b01c050d4431242f0f42b0a4490943b10c1f0742b0a417094130441f0340b0ac0701413044170340b044070140b04c070140d02c17 (by decide +kernel)

private theorem part16000 : Covers (small testPrime) 16000 16064 :=
  checked _ 16000 64 0x44110340b02c070140507c130441f0340b04c070140d02c1d01c0505c070141101c0502c1301c0503407014070140507c070144905c1704c110440d02c0b01c050144304c110ac0d02c2501c0507c07 (by decide +kernel)

private theorem part16064 : Covers (small testPrime) 16064 16128 :=
  checked _ 16064 64 0x1c0505c070141104c0d02c0d01c0501c0505c1f04c110940d02c1301c050340b05c07014110340b02c070140504c070140d02c1701c050441f0340b13c0701413044110340b02c07014050f41705c13 (by decide +kernel)

private theorem part16128 : Covers (small testPrime) 16128 16192 :=
  checked _ 16128 64 0x2c0d01c0501c0502c070140503407014070142901c050740d02c1701c05044130340b03407014070140510c0d02c1301c050340701407014050ac250ec2507c1d07c1d05c1f04c1104c0d02c0d01c05 (by decide +kernel)

private theorem part16192 : Covers (small testPrime) 16192 16256 :=
  checked _ 16192 64 0x340b03407014070145301c050ec07014350340b0bc07014290340b0bc070141d10c1705c13044110340b02c070140507c0d02c2501c0504c070140d02c0b01c050140d02c1d01c0505c1f04c1104c0d (by decide +kernel)

private theorem part16256 : Covers (small testPrime) 16256 16320 :=
  checked _ 16256 64 0x940d02c1f01c0510c0d02c1301c050340b02c07014050ac0701413044170340b044070140b04c070140d01c0501c0502c070140507c1d05c3d04c1104c0d02c0d01c0501c050141f0741707c1304413 (by decide +kernel)

private theorem part16320 : Covers (small testPrime) 16320 16384 :=
  checked _ 16320 64 0x143d05c3504c110bc0d02c2901c050ec1f0741d07c1705c13044110340b02c070140501c0505c07014110f40d02c8b01c050ac07014250a43507c1d0bc1f05c2904c110bc0d02c1d01c0505c0701411 (by decide +kernel)

theorem coverR20Small3 : Covers (small testPrime) 12288 16384 :=
  (join (join (join (join (join (join part12288 part12352) (join part12416 part12480)) (join (join part12544 part12608) (join part12672 part12736))) (join (join (join part12800 part12864) (join part12928 part12992)) (join (join part13056 part13120) (join part13184 part13248)))) (join (join (join (join part13312 part13376) (join part13440 part13504)) (join (join part13568 part13632) (join part13696 part13760))) (join (join (join part13824 part13888) (join part13952 part14016)) (join (join part14080 part14144) (join part14208 part14272))))) (join (join (join (join (join part14336 part14400) (join part14464 part14528)) (join (join part14592 part14656) (join part14720 part14784))) (join (join (join part14848 part14912) (join part14976 part15040)) (join (join part15104 part15168) (join part15232 part15296)))) (join (join (join (join part15360 part15424) (join part15488 part15552)) (join (join part15616 part15680) (join part15744 part15808))) (join (join (join part15872 part15936) (join part16000 part16064)) (join (join part16128 part16192) (join part16256 part16320))))))

end PrimeRelations.Certificate
end

section
namespace PrimeRelations.Certificate

private theorem part20480 : Covers (small testPrime) 20480 20544 :=
  checked _ 20480 64 0x4c0d02c0d01c0501c0505c1f04c110f40d02c1301c0503407014070140b07c0701413044590340b0ec070143501c050bc070142904c110bc0d02c1d01c0505c3d04c110f40d02c2b01c050940d02c1f (by decide +kernel)

private theorem part20544 : Covers (small testPrime) 20544 20608 :=
  checked _ 20544 64 0x2c1301c050340b02c07014050ac0d02c1301c0503407014070140504c110ec0d02c1d01c0505c0d02c1101c0502c07014050340b05c070141104c0d02c0d01c0501c050ec2507c1d07c1d05c4f04c11 (by decide +kernel)

private theorem part20608 : Covers (small testPrime) 20608 20672 :=
  checked _ 20608 64 0x2c1101c0502c2b01c05094351641f074530ac1716413044470340b1ac070143b04c110d40d02c2f01c050a40d02c2f01c05074070141701c050441f0340b04c070140d02c0b01c05014070141101c05 (by decide +kernel)

private theorem part20672 : Covers (small testPrime) 20672 20736 :=
  checked _ 20672 64 0x340b05c070141113c0d02c1301c050340b0a4070142f07c1d0746105c1704c110440d02c0b01c05014490340b04c070140d02c0b01c050146d01c050ac1f05c2504c1107c0d02c4301c0504c070140d (by decide +kernel)

private theorem part20736 : Covers (small testPrime) 20736 20800 :=
  checked _ 20736 64 0x140d01c0501c05044490340b10c070142b07c1d0941f05c1f04c110ac0d02c1301c0503407014070141704c110440d02c0b01c050141f01c050940701413044350340b0bc07014290340b164070141d (by decide +kernel)

private theorem part20800 : Covers (small testPrime) 20800 20864 :=
  checked _ 20800 64 0x1c050340b0a407014290f41f0744307c170f4130442b0340b094070141f01c050940d02c1301c050340b044070140b03407014070141701c050441f0340b04c070140d01c0501c0502c070140504c07 (by decide +kernel)

private theorem part20864 : Covers (small testPrime) 20864 20928 :=
  checked _ 20864 64 0x340b02c07014050ac070142507c1d07c1d05c4904c1104c0d02c0d01c0501c0502c4901c050ac1f05c2504c1107c0d02c4301c0504c070140d02c0b01c050142b05c1d04c1105c0d02c1101c0502c13 (by decide +kernel)

private theorem part20928 : Covers (small testPrime) 20928 20992 :=
  checked _ 20928 64 0x2c070140507c0d02c1301c050340b02c070140501c05074070141701c050441f0340b0ac0701413044170340b044070140b04c070140d01c0501c05044070140b09407014130441d0340b05c0701411 (by decide +kernel)

private theorem part20992 : Covers (small testPrime) 20992 21056 :=
  checked _ 20992 64 0x4c110ac0d02c2501c0507c0d02c2501c0504c070140d02c0b01c050140d02c2f01c050a413044290340b074070141707c13044130340b03407014070140501c050441f0340b0f40701413044110340b (by decide +kernel)

private theorem part21056 : Covers (small testPrime) 21056 21120 :=
  checked _ 21056 64 0xf407014130340b03407014070140507c0d02c1f01c0504c0d02c0d01c0501c05044070140b01c050140d02c2f01c050a40d02c5301c0507413044170340b044070140b10c070143d07c1d10c2505c3d (by decide +kernel)

private theorem part21120 : Covers (small testPrime) 21120 21184 :=
  checked _ 21120 64 0x44250340b04c070140d02c3b01c050740d02c1701c05044070140b1b40701413044170340b044070140b1fc070141301c050340b02c07014050f42b05c6104c1113c0d02c2b01c05094130441f0340b (by decide +kernel)

private theorem part21184 : Covers (small testPrime) 21184 21248 :=
  checked _ 21184 64 0x140b03407014070141107c0d02c1301c0503407014070140501c05044070140b04c070140d01c0501c050741f05c1704c110440d02c0b01c05014070142f01c050a407014470340b074070141701c05 (by decide +kernel)

private theorem part21248 : Covers (small testPrime) 21248 21312 :=
  checked _ 21248 64 0xac13044250340b07c070142505c2904c110bc0d02c1d01c0505c0d02c1101c0502c07014051240d02c4301c050f43b05c4304c110f40d02c2b01c050942b05c1f04c110940d02c1301c050340b04407 (by decide +kernel)

private theorem part21312 : Covers (small testPrime) 21312 21376 :=
  checked _ 21312 64 0x44070140b0ac070141301c050340b044070140b04c070140d02c1101c0502c070140501c0502c1f01c050ac070141301c050340b1ac070141d04c1105c0d02c1101c0502c070140510c1f0743d0bc17 (by decide +kernel)

private theorem part21376 : Covers (small testPrime) 21376 21440 :=
  checked _ 21376 64 0x741707c13044130340b03407014070141701c050440d02c0b01c050140d02c1101c0502c2501c0507c1d05c1f04c1104c0d02c0d01c0501c0505c07014110940d02c1f01c0510c0701413044170340b (by decide +kernel)

private theorem part21440 : Covers (small testPrime) 21440 21504 :=
  checked _ 21440 64 0x340b05c07014110940d02c1301c050340b0ec070141d0340b05c070141101c0502c1301c050340b05c070141101c0502c2501c0507c070144305c1704c110440d02c0b01c050142b0943b0941f0741f (by decide +kernel)

private theorem part21504 : Covers (small testPrime) 21504 21568 :=
  checked _ 21504 64 0x2c4f01c0504c110740d02c1701c05044430340b04c070140d02c3501c050741f0741709413044130340b0340701407014110340b02c07014051240d02c2b01c05094130441f0340b0f4070141301c05 (by decide +kernel)

private theorem part21568 : Covers (small testPrime) 21568 21632 :=
  checked _ 21568 64 0x2c2f01c050a43d05c6b04c110740d02c1701c050441f0340b07c0701413044470340b14c070143b01c050d40d02c2f01c050a40d02c3501c0507413044170340b044070140b0ac070142504c1107c0d (by decide +kernel)

private theorem part21632 : Covers (small testPrime) 21632 21696 :=
  checked _ 21632 64 0x13c07014490f43b10c430d43d0ec2f22c2b0a44f0942f0ac1f074250941707c130446d0340b04c070140d02c0b01c050141f01c0513c1707413044170340b044070140b07c070144f0340b04c070140d (by decide +kernel)

private theorem part21696 : Covers (small testPrime) 21696 21760 :=
  checked _ 21696 64 0x2c7f01c0513c13044490340b10c070143d0340b184070144f01c050ac1f05c2504c1107c0d02c4301c0504c070140d02c1701c050441f0340b0940701413044170340b044070140b034070140701405 (by decide +kernel)

private theorem part21760 : Covers (small testPrime) 21760 21824 :=
  checked _ 21760 64 0x140504c110a40d02c1d01c0505c070141104c0d02c0d01c0501c050140d02c1d01c0505c07014110340b02c070140501c050ec1f0741d1fc1705c13044110340b02c070140519c2b05c6104c1134c0d (by decide +kernel)

private theorem part21824 : Covers (small testPrime) 21824 21888 :=
  checked _ 21824 64 0x1c050ec13044350340b0bc070142901c051ac2507c1d07c1d05c1f04c1104c0d02c0d01c0501c0507407014170ac13044250340b07c070142b05c1d04c1105c0d02c1101c0502c1301c050340b02c07 (by decide +kernel)

private theorem part21888 : Covers (small testPrime) 21888 21952 :=
  checked _ 21888 64 0x5c13044110340b02c070140519c17194130441d0340b05c070141110c0d02c3d01c0510c350ec3d0bc350ac290bc250ac2907c1d0a42505c1d04c1105c0d02c1101c0502c0d01c0501c050140701405 (by decide +kernel)

private theorem part21952 : Covers (small testPrime) 21952 22016 :=
  checked _ 21952 64 0x2c0b01c050140d01c0501c0505c1f04c110ac0d02c1301c0503407014070141104c0d02c0d01c0501c0502c07014050340b044070140b04c070140d02c1d01c0505c2b04c110940d02c1f01c051fc17 (by decide +kernel)

private theorem part22016 : Covers (small testPrime) 22016 22080 :=
  checked _ 22016 64 0x94070141f0741d0941705c13044110340b02c070140503407014070140b04c070140d02c1701c050440d02c0b01c05014130443b0340b0d4070142f0340b0a4070142901c050740d02c1701c050440d (by decide +kernel)

private theorem part22080 : Covers (small testPrime) 22080 22144 :=
  checked _ 22080 64 0x440d02c0b01c050140d01c0501c05014070141101c0502c2501c0507c1d0a42b05c2904c110740d02c1701c05044130340b0340701407014051240d02c1301c050340b044070140b0f4070142b0340b (by decide +kernel)

private theorem part22144 : Covers (small testPrime) 22144 22208 :=
  checked _ 22144 64 0x1c0507c1d0ec1f05c1d04c1105c0d02c1101c0502c07014050340b05c070141113c0d02c4901c0510c070143d0ec4710c3511c3d0bc3b0ac290d4250bc2f07c1d0a42505c2904c110740d02c1701c05 (by decide +kernel)

private theorem part22208 : Covers (small testPrime) 22208 22272 :=
  checked _ 22208 64 0x4c070140d01c0501c05014250340b07c070141f0340b04c070140d01c0501c05044070140b0ac070142507c1d07c1d05c6704c1104c0d02c0d01c0501c0511c3d07c1d0f43505c4304c110ac0d02c25 (by decide +kernel)

private theorem part22272 : Covers (small testPrime) 22272 22336 :=
  checked _ 22272 64 0x5c1f04c1107c0d02c1301c0503407014070141101c0502c1301c050340b02c070140501c050a41f0744713c1707413044170340b044070140b18407014130441d0340b05c070141107c0d02c3d01c05 (by decide +kernel)

private theorem part22336 : Covers (small testPrime) 22336 22400 :=
  checked _ 22336 64 0x2c1101c0502c6101c0504c0d02c0d01c0501c050144904c1110c0d02c3d01c051240d02c4301c050ac0d02c2501c0507c130442b0340b04c070140d02c0b01c05014130340b03407014070141d0941f (by decide +kernel)

private theorem part22400 : Covers (small testPrime) 22400 22464 :=
  checked _ 22400 64 0x4c070140d02c1101c0502c1f01c0504c110740d02c1701c05044070140b094070141f0340b0940701413044170340b044070140b03407014070141707c13044250340b04c070140d02c1d01c0505c0d (by decide +kernel)

private theorem part22464 : Covers (small testPrime) 22464 22528 :=
  checked _ 22464 64 0x2c4f01c050ac29164250a43b07c1d0d41f05c2f04c110a40d02c3b01c05074070141709413044130340b0340701407014170340b044070140b03407014070141701c05044250340b07c07014670340b (by decide +kernel)

private theorem part22528 : Covers (small testPrime) 22528 22592 :=
  checked _ 22528 64 0x2c0b01c050142b04c110940d02c1f01c050941705c13044110340b02c070140503407014070140b01c050143d0942919c1f0746107c170ac13044250340b07c070144901c0504c1105c0d02c1101c05 (by decide +kernel)

private theorem part22592 : Covers (small testPrime) 22592 22656 :=
  checked _ 22592 64 0x340b05c070141104c0d02c0d01c0501c0502c1f01c0509413044130340b03407014070141d0340b05c070141110c0d02c3d01c05184250a46707c1d0ac1f05c2504c1107c0d02c4301c0504c070140d (by decide +kernel)

private theorem part22656 : Covers (small testPrime) 22656 22720 :=
  checked _ 22656 64 0xec070141d01c0505c070141110c0d02c1301c050340b05c07014110ac0d02c2501c0507c0d02c2b01c0504c110bc0d02c1d01c0505c13044110340b02c070140501c0502c1301c050340b02c0701405 (by decide +kernel)

private theorem part22720 : Covers (small testPrime) 22720 22784 :=
  checked _ 22720 64 0x1c0504c0d02c0d01c0501c0505c0d02c1101c0502c1301c050340b07407014170ac13044250340b07c070144301c0504c070140d02c6501c0511c2b0a459094290ec1f0743507c170bc13044290340b (by decide +kernel)

private theorem part22784 : Covers (small testPrime) 22784 22848 :=
  checked _ 22784 64 0x1c0505c070141104c0d02c0d01c0501c05044070140b094070141f04c110ac0d02c1301c050340b0a4070142f04c110740d02c1701c050443d0340b04c070140d02c0b01c050142504c1107c0d02c25 (by decide +kernel)

private theorem part22848 : Covers (small testPrime) 22848 22912 :=
  checked _ 22848 64 0x14070140501c050a43d0942f0f41f0742b09417094130441f0340b07c07014130340b03407014070141d01c0505c07014110f40d02c4901c050ac1f074250a41707c130441f0340b04c070140d02c1d (by decide +kernel)

private theorem part22912 : Covers (small testPrime) 22912 22976 :=
  checked _ 22912 64 0x1c0501c050ec070143519c490bc610ac2913c250a44907c1d10c1f05c3d04c1110c0d02c3d01c050ac070142504c1107c0d02c2501c0504c070140d02c1d01c0505c0d02c1101c0502c1301c0503407 (by decide +kernel)

private theorem part22976 : Covers (small testPrime) 22976 23040 :=
  checked _ 22976 64 0x940d02c1f01c051840d02c1301c050340b02c070140507c170ec13044350340b0bc070142901c050d42b07c1d0942b05c1f04c110f40d02c1301c050340b044070140b07c070141f0340b04c070140d (by decide +kernel)

private theorem part23040 : Covers (small testPrime) 23040 23104 :=
  checked _ 23040 64 0x441f0340b09407014130340b0340701407014050340b0bc070142904c111ac0d02c1d01c0505c070141101c0502c2b01c050941f0741f0741707c13044130340b03407014070140b01c050142b04c11 (by decide +kernel)

private theorem part23104 : Covers (small testPrime) 23104 23168 :=
  checked _ 23104 64 0x1c050340b074070141704c110440d02c0b01c050141f01c0507c1707413044170340b044070140b01c050140d02c2901c0514c2b05c1d04c1105c0d02c1101c0502c1301c050340b074070141709413 (by decide +kernel)

private theorem part23168 : Covers (small testPrime) 23168 23232 :=
  checked _ 23168 64 0x7c0d02c1301c0503407014070140b01c050141f074590941714c13044590340b11c070146b0340b0ec070143504c110bc0d02c2901c050bc1f0741d10c1705c13044110340b02c07014050ac0d02c13 (by decide +kernel)

private theorem part23232 : Covers (small testPrime) 23232 23296 :=
  checked _ 23232 64 0x2c070140504c110740d02c1701c05044070140b04c070140d02c2f01c050742b09417094130441f0340b0ac07014130340b03407014070140b04c070140d02c2901c050a40d02c1d01c0505c0701411 (by decide +kernel)

private theorem part23296 : Covers (small testPrime) 23296 23360 :=
  checked _ 23296 64 0x1417094130441f0340b07c07014130340b03407014070140b01c05014130441d0340b05c070141107c0d02c1301c0503407014070141701c050442b0340b094070141f04c110ac0d02c1301c050340b (by decide +kernel)

private theorem part23360 : Covers (small testPrime) 23360 23424 :=
  checked _ 23360 64 0x941705c13044110340b02c07014050340b02c0701405034070140701429094250bc1f0741d1241705c13044110340b02c07014051b40d02c1301c050340701407014170f413044130340b0340701407 (by decide +kernel)

private theorem part23424 : Covers (small testPrime) 23424 23488 :=
  checked _ 23424 64 0x14c9705c3b04c110d40d02c2f01c050a46105c3504c110740d02c1701c05044430340b0f4070143d04c111840d02c2b01c050940d02c1f01c0507c0d02c1301c050340b05c070141101c0502c1f01c05 (by decide +kernel)

private theorem part23488 : Covers (small testPrime) 23488 23552 :=
  checked _ 23488 64 0x4c1110c0d02c2b01c05094070141f0741d0ac1705c13044110340b02c070140504c070140d02c3501c050bc6d05c2904c111c40d02c1d01c0505c3d04c1104c0d02c0d01c0501c051ac250ec4707c1d (by decide +kernel)

private theorem part23552 : Covers (small testPrime) 23552 23616 :=
  checked _ 23552 64 0x4c110740d02c1701c050443d0340b10c070143d04c110ac0d02c2501c0507c1d0a42505c3504c110740d02c1701c050440d02c0b01c05014070141101c0502c1301c0503407014070140b0f40701449 (by decide +kernel)

private theorem part23616 : Covers (small testPrime) 23616 23680 :=
  checked _ 23616 64 0x140d02c0b01c05014250340b07c070144905c1d04c1105c0d02c1101c0502c1f01c0504c070140d01c0501c05044070140b04c070140d02c2901c0514c130441d0340b05c070141107c0d02c6101c05 (by decide +kernel)

private theorem part23680 : Covers (small testPrime) 23680 23744 :=
  checked _ 23680 64 0x14350f41f074430ac170f4130442b0340b094070141f04c110940d02c1301c050340b05c07014110340b02c07014050340b074070141704c110440d02c0b01c050142501c0507c130443d0340b04c07 (by decide +kernel)

private theorem part23744 : Covers (small testPrime) 23744 23808 :=
  checked _ 23744 64 0xac0d02c1301c050340b044070140b04c070140d02c2f01c050a40d02c4701c05074070141707c130441f0340b04c070140d02c1d01c0505c070141101c0502c1f01c0504c070140d01c0501c050a407 (by decide +kernel)

private theorem part23808 : Covers (small testPrime) 23808 23872 :=
  checked _ 23808 64 0x2c070140501c0505c2504c1104c0d02c0d01c0501c050140d02c0b01c050142b04c110940d02c1f01c0507c1705c13044110340b02c070140501c050441f0340b04c070140d02c1d01c0505c0701411 (by decide +kernel)

private theorem part23872 : Covers (small testPrime) 23872 23936 :=
  checked _ 23872 64 0x2c2901c050740d02c1701c050443d0340b0ac070142501c0507c13044250340b04c070140d02c0b01c050140d02c1d01c0505c07014110340b02c0701405094250ec1f0741d07c1705c13044110340b (by decide +kernel)

private theorem part23936 : Covers (small testPrime) 23936 24000 :=
  checked _ 23936 64 0x7c1d05cc104c1104c0d02c0d01c0501c0502c1f01c050f407014130340b03407014070140b07c070141f01c0504c110740d02c1701c05044070140b07c070142505c3b04c110d40d02c2f01c050a40d (by decide +kernel)

private theorem part24000 : Covers (small testPrime) 24000 24064 :=
  checked _ 24000 64 0x140d02c0b01c050140d02c5901c0514c13044530340b11c07014470340b0ec070143501c050bc6105c2904c110a40d02c1d01c0505c4904c1110c0d02c3d01c0525c070144f01c050ac250bc2507c1d (by decide +kernel)

private theorem part24064 : Covers (small testPrime) 24064 24128 :=
  checked _ 24064 64 0x14170340b044070140b0f4070144f04c110ac0d02c2501c0507c1d05c1f04c1104c0d02c0d01c0501c05044070140b07c07014130442f0340b0a4070142f01c05074250941707c13044250340b04c07 (by decide +kernel)

private theorem part24128 : Covers (small testPrime) 24128 24192 :=
  checked _ 24128 64 0x13c07014490340b0ac070142504c1107c0d02c6701c0504c0d02c0d01c0501c050744305c1704c110440d02c0b01c050142b0340b094070141f04c110940d02c1301c050340b0a407014350340b07407 (by decide +kernel)

private theorem part24192 : Covers (small testPrime) 24192 24256 :=
  checked _ 24192 64 0x5c1f04c1107c0d02c1301c0503407014070140b01c050141301c050340b05c070141110c0d02c3d01c050ac0d02c2501c0507c1d05c2504c1104c0d02c0d01c0501c050140d02c1701c050443d0340b (by decide +kernel)

private theorem part24256 : Covers (small testPrime) 24256 24320 :=
  checked _ 24256 64 0x741712413044130340b03407014070140b07c070142b04c1104c0d02c0d01c0501c0507413044170340b044070140b07c070142b05c1704c110440d02c0b01c050141301c0503407014070141d0941f (by decide +kernel)

private theorem part24320 : Covers (small testPrime) 24320 24384 :=
  checked _ 24320 64 0x4c070140d01c0501c05074070141704c110440d02c0b01c050143d0d43510c2f0bc2b0a429094251641f0741d07c1705c13044110340b02c070140501c050740d02c1701c050440d02c0b01c050141f (by decide +kernel)

private theorem part24384 : Covers (small testPrime) 24384 24448 :=
  checked _ 24384 64 0xbc0d02c1d01c0505c07014110340b02c07014050340b02c07014050340b0bc070141d07c1705c13044110340b02c070140501c0502c1301c050340b07407014170340b044070140b01c050141f0340b (by decide +kernel)

private theorem part24448 : Covers (small testPrime) 24448 24512 :=
  checked _ 24448 64 0x340b04c070140d02c1d01c0505c07014110340b02c070140504c110a40d02c1d01c0505c4304c110f40d02c4901c0510c070142b0a4590943511c1f074710ac170ec13044350340b0bc070142904c11 (by decide +kernel)

private theorem part24512 : Covers (small testPrime) 24512 24576 :=
  checked _ 24512 64 0x94130441f0340b07c0701413044110340b02c070140501c0502c2501c0507c070142505c3b04c110d40d02c2f01c050a40d02c2901c050740d02c1701c05044430340b04c070140d01c0501c050141f (by decide +kernel)

theorem coverR20Small5 : Covers (small testPrime) 20480 24576 :=
  (join (join (join (join (join (join part20480 part20544) (join part20608 part20672)) (join (join part20736 part20800) (join part20864 part20928))) (join (join (join part20992 part21056) (join part21120 part21184)) (join (join part21248 part21312) (join part21376 part21440)))) (join (join (join (join part21504 part21568) (join part21632 part21696)) (join (join part21760 part21824) (join part21888 part21952))) (join (join (join part22016 part22080) (join part22144 part22208)) (join (join part22272 part22336) (join part22400 part22464))))) (join (join (join (join (join part22528 part22592) (join part22656 part22720)) (join (join part22784 part22848) (join part22912 part22976))) (join (join (join part23040 part23104) (join part23168 part23232)) (join (join part23296 part23360) (join part23424 part23488)))) (join (join (join (join part23552 part23616) (join part23680 part23744)) (join (join part23808 part23872) (join part23936 part24000))) (join (join (join part24064 part24128) (join part24192 part24256)) (join (join part24320 part24384) (join part24448 part24512))))))

end PrimeRelations.Certificate
end

section
namespace PrimeRelations.Certificate

private theorem part8192 : Covers (small testPrime) 8192 8256 :=
  checked _ 8192 64 0xac1f05c2504c1107c0d02c8b01c0504c070140d01c0501c050741f05c1704c110440d02c0b01c05014070141107c0d02c1f01c0504c070140d01c0501c050ec070143507c1d0bc2505c2904c110bc0d (by decide +kernel)

private theorem part8256 : Covers (small testPrime) 8256 8320 :=
  checked _ 8256 64 0x440d02c0b01c050141f0340b0f407014130340b03407014070143507c1d0bc1f05c2904c110a40d02c1d01c0505c070141101c0502c2b01c05094070141f04c1110c0d02c1301c050340b0a4070141d (by decide +kernel)

private theorem part8320 : Covers (small testPrime) 8320 8384 :=
  checked _ 8320 64 0x340b03407014070143b0340b0d4070142f01c050a40d02c2f01c050741f0741707c13044130340b03407014070140b01c050142504c1107c0d02c1f01c0504c0d02c0d01c0501c0502c070140504c11 (by decide +kernel)

private theorem part8384 : Covers (small testPrime) 8384 8448 :=
  checked _ 8384 64 0xf40d02c1301c0503407014070140b094070141f07429094170a4130441d0340b05c07014110340b02c070140512407014430340b0f407014430d4170f4130442b0340b094070141f074170941304413 (by decide +kernel)

private theorem part8448 : Covers (small testPrime) 8448 8512 :=
  checked _ 8448 64 0x141301c050340b0a4070144704c110740d02c1701c05044070140b01c0501413044290340b0740701417094130441f0340b07c070141301c0503407014070141d01c0505c13044110340b02c0701405 (by decide +kernel)

private theorem part8512 : Covers (small testPrime) 8512 8576 :=
  checked _ 8512 64 0x5c2904c110740d02c1701c050441f0340b13c070141301c050340b044070140b07c070143d01c0504c110ec0d02c3501c050bc1f05c2904c110a40d02c1d01c0505c070141101c0502c0d01c0501c05 (by decide +kernel)

private theorem part8576 : Covers (small testPrime) 8576 8640 :=
  checked _ 8576 64 0x7c1d0d42b05c2f04c110a40d02c3b01c0507413044170340b044070140b07c070141f05c1704c110440d02c0b01c0501407014110340b02c070140522c0701413044170340b044070140b07c070146d (by decide +kernel)

private theorem part8640 : Covers (small testPrime) 8640 8704 :=
  checked _ 8640 64 0x5c0d02c1101c0502c0d01c0501c05014070143501c0507413044170340b044070140b04c070140d02c1101c0502c2b01c0504c070140d01c0501c0507413044170340b044070140b01c05014250d43b (by decide +kernel)

private theorem part8704 : Covers (small testPrime) 8704 8768 :=
  checked _ 8704 64 0x141707c13044250340b04c070140d02c1d01c0505c0d02c1101c0502c07014050ac070141301c0503407014070143504c110bc0d02c2901c050ec070141d0340b05c07014110340b02c070140504c11 (by decide +kernel)

private theorem part8768 : Covers (small testPrime) 8768 8832 :=
  checked _ 8768 64 0x340b02c07014050941f0741f0741710c13044130340b0340701407014110ac0d02c1301c050340b02c070140504c110440d02c0b01c050140d01c0501c050d4130442f0340b0a407014470340b07407 (by decide +kernel)

private theorem part8832 : Covers (small testPrime) 8832 8896 :=
  checked _ 8832 64 0x2c070140507c070142505c3504c110740d02c1701c050440d02c0b01c050140d02c1101c0502c1f01c0504c110bc0d02c2901c050bc070141d1b41705c13044110340b02c07014050f40d02c1301c05 (by decide +kernel)

private theorem part8896 : Covers (small testPrime) 8896 8960 :=
  checked _ 8896 64 0x14050340b02c070140507c070142b0340b04c070140d02c3501c050bc13044290340b14c070141d0340b05c07014110340b02c07014050340b0740701417094130441f0340b10c0701413044110340b (by decide +kernel)

private theorem part8960 : Covers (small testPrime) 8960 9024 :=
  checked _ 8960 64 0x1c05014070140507c1d0d43d05c2f04c110a40d02c2901c050742505c1704c110440d02c0b01c050140d01c0501c0505c07014110340b02c070140507c130441f0340b04c070140d02c1101c0502c07 (by decide +kernel)

private theorem part9024 : Covers (small testPrime) 9024 9088 :=
  checked _ 9024 64 0xa40d02c1d01c0505c2504c1107c0d02c1f01c0504c070140d02c0b01c05014070140b01c050143d05c1d04c1105c0d02c1101c0502c2501c0507c0d02c2501c0504c110440d02c0b01c050140d02c0b (by decide +kernel)

private theorem part9088 : Covers (small testPrime) 9088 9152 :=
  checked _ 9088 64 0x141701c050440d02c0b01c050142504c1107c0d02c3d01c0504c0d02c0d01c0501c050141f04c1104c0d02c0d01c0501c050a4070145301c0507407014170340b044070140b04c070140d02c2901c05 (by decide +kernel)

private theorem part9152 : Covers (small testPrime) 9152 9216 :=
  checked _ 9152 64 0x1c0505c070141107c0d02c2b01c0504c0d02c0d01c0501c0507413044170340b044070140b0340701407014110f40d02c3d01c050ac0d02c2501c0507c0d02c1f01c0504c110440d02c0b01c0501407 (by decide +kernel)

private theorem part9216 : Covers (small testPrime) 9216 9280 :=
  checked _ 9216 64 0x740d02c1701c050440d02c0b01c0501413044110340b02c070140501c05044250340b04c070140d02c2901c050d40d02c1d01c0505c1f04c1104c0d02c0d01c0501c05044070140b03407014070141d (by decide +kernel)

private theorem part9280 : Covers (small testPrime) 9280 9344 :=
  checked _ 9280 64 0x14170340b044070140b04c070140d02c3501c050bc4f05c2904c110ec0d02c1d01c0505c6104c1113c0d02c2b01c050941f05c1f04c1110c0d02c1301c0503407014070142f07c1d0a42505c3504c11 (by decide +kernel)

private theorem part9344 : Covers (small testPrime) 9344 9408 :=
  checked _ 9344 64 0x7c130441f0340b04c070140d01c0501c0505c070141107c0d02c6701c0504c1105c0d02c1101c0502c4301c050f407014430340b0f4070142b0340b094070141f01c050940d02c1301c050340b07407 (by decide +kernel)

private theorem part9408 : Covers (small testPrime) 9408 9472 :=
  checked _ 9408 64 0x141f0741d07c1705c13044110340b02c070140501c050147f0340b25c070142b07c1d0946105c1f04c111840d02c1301c050340b074070141710c130443d0340b0f40701497094290ac1f0742507c17 (by decide +kernel)

private theorem part9472 : Covers (small testPrime) 9472 9536 :=
  checked _ 9472 64 0x1c0501c050a4130441d0340b05c07014110ac0d02c2501c0507c070143d04c1104c0d02c0d01c0501c0502c1f01c0507c170a4130442f0340b074070141701c050443d0340b1b4070142b0340b09407 (by decide +kernel)

private theorem part9536 : Covers (small testPrime) 9536 9600 :=
  checked _ 9536 64 0x10c1705c13044110340b02c07014050ac13044250340b07c070144f01c0504c110440d02c0b01c050143d04c1110c0d02c2b01c05094290a41f0742907c1707413044170340b044070140b01c050140d (by decide +kernel)

private theorem part9600 : Covers (small testPrime) 9600 9664 :=
  checked _ 9600 64 0x443d0340b04c070140d02c1101c0502c2501c0507c0d02c1f01c0504c110740d02c1701c05044070140b04c070140d02c2f01c050a40d02c5301c0507407014170340b044070140b01c05014070141d (by decide +kernel)

private theorem part9664 : Covers (small testPrime) 9664 9728 :=
  checked _ 9664 64 0x1c050340b05c070141101c0502c0d01c0501c05014070140501c050441f0340b07c07014130340b03407014070140b01c050144901c050ac290d4250ec2f07c1d0a46d05c3504c110740d02c1701c05 (by decide +kernel)

private theorem part9728 : Covers (small testPrime) 9728 9792 :=
  checked _ 9728 64 0xf4070142b01c05094070141f0340b094070141301c050340b02c07014050340b11c070144707c170ec13044350340b0bc070142901c050a40d02c1d01c0505c070141101c0502c070140507c0701413 (by decide +kernel)

private theorem part9792 : Covers (small testPrime) 9792 9856 :=
  checked _ 9792 64 0x2c1301c050340b02c07014050340b1c4070141d01c0505c4904c1110c0d02c3d01c050f43514c3d0bc470ac2911c250a43b07c1d0d41f05c2f04c110a40d02c2901c05074070141701c05044430340b (by decide +kernel)

private theorem part9856 : Covers (small testPrime) 9856 9920 :=
  checked _ 9856 64 0x140507c170bc13044290340b164070141d01c0505c0d02c1101c0502c2b01c0504c110740d02c1701c05044130340b03407014070140b01c05014250340b07c070142b0340b04c070140d02c1101c05 (by decide +kernel)

private theorem part9920 : Covers (small testPrime) 9920 9984 :=
  checked _ 9920 64 0x340b02c07014050940d02c1f01c050f40d02c1301c050340b044070140b094070141f01c051241705c13044110340b02c070140507c170bc130441d0340b05c070141101c0502c1301c050340b02c07 (by decide +kernel)

private theorem part9984 : Covers (small testPrime) 9984 10048 :=
  checked _ 9984 64 0xa40d02c2f01c0507413044170340b044070140b0ac07014130340b03407014070141d04c1105c0d02c1101c0502c07014050340b05c070141104c0d02c0d01c0501c050141f0340b0f4070141301c05 (by decide +kernel)

private theorem part10048 : Covers (small testPrime) 10048 10112 :=
  checked _ 10048 64 0x340b10c070143d04c110ac0d02c2501c0507c13044250340b04c070140d01c0501c050740d02c1701c050440d02c0b01c05014070141107c0d02c1f01c0504c070140d01c0501c050d4070142f01c05 (by decide +kernel)

private theorem part10112 : Covers (small testPrime) 10112 10176 :=
  checked _ 10112 64 0x1c0505c070141101c0502c1301c0503407014070141d0943505c1f04c110ac0d02c1301c050340b0bc070141d04c1105c0d02c1101c0502c2501c0507c0d02c6101c0504c110440d02c0b01c050143d (by decide +kernel)

private theorem part10176 : Covers (small testPrime) 10176 10240 :=
  checked _ 10176 64 0x1407014050942514c1f0741d0941705c13044110340b02c07014050340b07407014170ac13044130340b03407014070140b04c070140d01c0501c0505c1f04c1107c0d02c1301c050340b02c0701405 (by decide +kernel)

private theorem part10240 : Covers (small testPrime) 10240 10304 :=
  checked _ 10240 64 0x14470340b0ec070143501c050bc1f07429094170a4130441d0340b05c07014110340b02c070140504c070140d02c3b01c050740d02c1701c050440d02c0b01c050141f074170f413044130340b03407 (by decide +kernel)

private theorem part10304 : Covers (small testPrime) 10304 10368 :=
  checked _ 10304 64 0x340b05c07014110340b02c07014050340b05c070141110c0d02c3d01c051840d02c4f01c050ac13044250340b07c070144305c1704c110440d02c0b01c050141f0340b0940701413044530340b11c07 (by decide +kernel)

private theorem part10368 : Covers (small testPrime) 10368 10432 :=
  checked _ 10368 64 0x5c0d02c1101c0502c6d01c050ac290a4250943507c1d0743d05c1704c110440d02c0b01c050142504c1107c0d02c4301c0504c110440d02c0b01c050141f0340b04c070140d01c0501c05014070141d (by decide +kernel)

private theorem part10432 : Covers (small testPrime) 10432 10496 :=
  checked _ 10432 64 0x44110340b02c070140509413044130340b0340701407014170340b044070140b04c070140d02c1101c0502c1f01c0509413044130340b0340701407014050340b044070140b07c070144901c0504c11 (by decide +kernel)

private theorem part10496 : Covers (small testPrime) 10496 10560 :=
  checked _ 10496 64 0x1c050443d0340b184070142b01c050940d02c1f01c0507c1707413044170340b044070140b01c050141f074290941707413044170340b044070140b03407014070140501c050140d02c1d01c0505c13 (by decide +kernel)

private theorem part10560 : Covers (small testPrime) 10560 10624 :=
  checked _ 10560 64 0x740701417094130441f0340b0ac070141301c050340b074070141704c110440d02c0b01c05014070140b04c070140d02c1d01c0505c070141101c0502c1301c0503407014070142904c110740d02c17 (by decide +kernel)

private theorem part10624 : Covers (small testPrime) 10624 10688 :=
  checked _ 10624 64 0x14050f41f0743d07c17274130442b0340b094070141f01c0507c13044130340b03407014070140501c050bc1f0742907c1714c130441d0340b05c070141101c0502c1f01c050f4170a413044290340b (by decide +kernel)

private theorem part10688 : Covers (small testPrime) 10688 10752 :=
  checked _ 10688 64 0x3407014070140b01c05014070141701c05044670340b0ac07014250f42f07c1d0a43d05c2f04c110740d02c1701c05044250340b07c070141f0340b04c070140d01c0501c05044070140b0340701407 (by decide +kernel)

private theorem part10752 : Covers (small testPrime) 10752 10816 :=
  checked _ 10752 64 0x5c2504c1104c0d02c0d01c0501c050140d02c0b01c050140d02c0b01c050140d02c1101c0502c1301c0503407014070140507c1d0d41f05c1d04c1105c0d02c1101c0502c070140501c05044130340b (by decide +kernel)

private theorem part10816 : Covers (small testPrime) 10816 10880 :=
  checked _ 10816 64 0x2c1d01c0505c07014110340b02c07014050340b05c070141110c0d02c3d01c050ac0d02c2501c0507c13044250340b04c070140d02c4701c050740d02c1701c050440d02c0b01c050142507c1d07c1d (by decide +kernel)

private theorem part10880 : Covers (small testPrime) 10880 10944 :=
  checked _ 10880 64 0x940d02c1301c050340b044070140b03407014070140b04c070140d02c0b01c050142b04c1104c0d02c0d01c0501c05044130340b03407014070141d0340b05c070141107c0d02c1f01c0504c070140d (by decide +kernel)

private theorem part10944 : Covers (small testPrime) 10944 11008 :=
  checked _ 10944 64 0x2c1301c050340b14c070141d01c0505c070141107c0d02c2b01c0504c110bc0d02c2901c050d4130441d0340b05c070141101c0502c4301c050f413044430340b0f4070142b04c110940d02c1f01c05 (by decide +kernel)

private theorem part11008 : Covers (small testPrime) 11008 11072 :=
  checked _ 11008 64 0x141104c0d02c0d01c0501c0505c07014110340b02c070140504c110440d02c0b01c050141f0340b094070141301c0503407014070141d0340b05c07014110340b02c070140503407014070141107c0d (by decide +kernel)

private theorem part11072 : Covers (small testPrime) 11072 11136 :=
  checked _ 11072 64 0x1c05014670340b13c07014490340b10c070143d04c111240d02c4301c050ac2511c2507c1d07c1d05c2b04c1104c0d02c0d01c0501c050ec130441d0340b05c07014110340b02c070140501c0505c07 (by decide +kernel)

private theorem part11136 : Covers (small testPrime) 11136 11200 :=
  checked _ 11136 64 0x2c2501c0504c070140d02c1701c050440d02c0b01c050144304c110f40d02c4301c050f4070142b0943b0941f0741f0741709413044130340b0340701407014170340b044070140b034070140701405 (by decide +kernel)

private theorem part11200 : Covers (small testPrime) 11200 11264 :=
  checked _ 11200 64 0x141707c130442b0340b04c070140d02c1d01c0505c13044110340b02c070140507c0d02c1f01c0504c110ec0d02c1d01c0505c070141101c0502c3d01c0510c2505c3d04c110ac0d02c2501c0507c0d (by decide +kernel)

private theorem part11264 : Covers (small testPrime) 11264 11328 :=
  checked _ 11264 64 0x340b044070140b03407014070140504c110440d02c0b01c050144901c050ac290a4250948907c1d0741f05c1704c110440d02c0b01c05014070141d04c1105c0d02c1101c0502c07014050340b07407 (by decide +kernel)

private theorem part11328 : Covers (small testPrime) 11328 11392 :=
  checked _ 11328 64 0x14070141101c0502c2501c0507c13044430340b04c070140d02c0b01c050142b0340b04c070140d01c0501c0502c1301c050340b02c070140507c070142b0340b04c070140d02c2901c050741304417 (by decide +kernel)

private theorem part11392 : Covers (small testPrime) 11392 11456 :=
  checked _ 11392 64 0x340b1b4070146701c050ac1f05c2504c1107c0d02c4f01c0504c070140d02c0b01c050144f01c05124250a42b07c1d0941f05c1f04c1128c0d02c1301c0503407014070141707c13044130340b03407 (by decide +kernel)

private theorem part11456 : Covers (small testPrime) 11456 11520 :=
  checked _ 11456 64 0x1c050140d02c0b01c050140d01c0501c05044070140b04c070140d02c1d01c0505c1f04c1110c0d02c1301c050340b02c07014050ac13044250340b07c070148b01c0504c110740d02c1701c050443d (by decide +kernel)

private theorem part11520 : Covers (small testPrime) 11520 11584 :=
  checked _ 11520 64 0x44070140b0940701413044290340b0d4070141d0340b05c07014110f40d02c4301c050f4130442b0340b094070141f0340b094070141301c050340b044070140b03407014070140501c050440d02c0b (by decide +kernel)

private theorem part11584 : Covers (small testPrime) 11584 11648 :=
  checked _ 11584 64 0x1c0501c050142b0340b04c070140d02c5901c0511c130446b0340b0ec07014350ac170bc13044290340b0bc070141d04c1105c0d02c1101c0502c070140501c0502c1f01c0504c110740d02c1701c05 (by decide +kernel)

private theorem part11648 : Covers (small testPrime) 11648 11712 :=
  checked _ 11648 64 0xf40d02c9d01c051b4130442b0340b094070141f0741d19c1705c13044110340b02c07014050f40d02c4901c0510c130442b0340b094070141f01c050ac070141301c050340b05c070141104c0d02c0d (by decide +kernel)

private theorem part11712 : Covers (small testPrime) 11712 11776 :=
  checked _ 11712 64 0x2c1301c050340b02c070140507c070142505c4704c111ac0d02c3b01c050d40d02c2f01c050a44305c2f04c110740d02c1701c050442b0340b094070141f0340b28c07014130441d0340b05c0701411 (by decide +kernel)

private theorem part11776 : Covers (small testPrime) 11776 11840 :=
  checked _ 11776 64 0x2c1101c0502c07014050ac070142507c1d07c1d05c1f04c1104c0d02c0d01c0501c05014070141107c0d02c1301c0503407014070142901c050740d02c1701c05044130340b03407014070140501c05 (by decide +kernel)

private theorem part11840 : Covers (small testPrime) 11840 11904 :=
  checked _ 11840 64 0xac0d02c2501c0507c0d02c1f01c0504c110a40d02c1d01c0505c070141101c0502c1301c0503407014070140510c170d4130442f0340b0a4070143507c1d0742505c1704c110440d02c0b01c050140d (by decide +kernel)

private theorem part11904 : Covers (small testPrime) 11904 11968 :=
  checked _ 11904 64 0x11c0d02c1d01c0505c0d02c1101c0502c07014050340b074070141701c05044070140b04c070140d01c0501c050a40d02c2f01c050741f05c1704c110440d02c0b01c05014070140b0f4070143d01c05 (by decide +kernel)

private theorem part11968 : Covers (small testPrime) 11968 12032 :=
  checked _ 11968 64 0x2c2901c050a40d02c1d01c0505c07014110940d02c1301c0503407014070141d0340b05c070141101c0502c1f01c0504c0d02c0d01c0501c0505c07014110ac0d02c2501c0507c1d0bc2505c2904c11 (by decide +kernel)

private theorem part12032 : Covers (small testPrime) 12032 12096 :=
  checked _ 12032 64 0x4c110440d02c0b01c050140d02c2901c050ec130441d0340b05c070141104c0d02c0d01c0501c0505c0d02c1101c0502c0d01c0501c05014070141701c05044070140b07c070142501c0504c070140d (by decide +kernel)

private theorem part12096 : Covers (small testPrime) 12096 12160 :=
  checked _ 12096 64 0x2c4f01c05124251c44307c1d0f43b05c4904c1110c0d02c2b01c050941f0741f074170ac13044130340b03407014070140b04c070140d02c2901c0507407014170ac13044250340b07c070142501c05 (by decide +kernel)

private theorem part12160 : Covers (small testPrime) 12160 12224 :=
  checked _ 12160 64 0x340b03407014070141704c110440d02c0b01c050141f01c0509407014130442f0340b07407014170340b044070140b01c05014250340b07c070148b05c1d04c1105c0d02c1101c0502c6d01c0519c0d (by decide +kernel)

private theorem part12224 : Covers (small testPrime) 12224 12288 :=
  checked _ 12224 64 0x340b074070141712413044130340b03407014070141107c0d02c2b01c0504c070140d02c1101c0502c1301c050340b164070141d04c1105c0d02c1101c0502c0d01c0501c050741f074170ac1304413 (by decide +kernel)

theorem coverR20Small2 : Covers (small testPrime) 8192 12288 :=
  (join (join (join (join (join (join part8192 part8256) (join part8320 part8384)) (join (join part8448 part8512) (join part8576 part8640))) (join (join (join part8704 part8768) (join part8832 part8896)) (join (join part8960 part9024) (join part9088 part9152)))) (join (join (join (join part9216 part9280) (join part9344 part9408)) (join (join part9472 part9536) (join part9600 part9664))) (join (join (join part9728 part9792) (join part9856 part9920)) (join (join part9984 part10048) (join part10112 part10176))))) (join (join (join (join (join part10240 part10304) (join part10368 part10432)) (join (join part10496 part10560) (join part10624 part10688))) (join (join (join part10752 part10816) (join part10880 part10944)) (join (join part11008 part11072) (join part11136 part11200)))) (join (join (join (join part11264 part11328) (join part11392 part11456)) (join (join part11520 part11584) (join part11648 part11712))) (join (join (join part11776 part11840) (join part11904 part11968)) (join (join part12032 part12096) (join part12160 part12224))))))

end PrimeRelations.Certificate
end

section
namespace PrimeRelations.SignedBridge

open Finset Real
open scoped ComplexConjugate

theorem product_replacement {F S A B : ℂ} {m d : ℝ}
    (ha : ‖A‖ ≤ m) (hb : ‖B‖ ≤ m) (hf : ‖F-A‖ ≤ d) (hs : ‖S-B‖ ≤ d) :
    ‖F^2*conj S - A^2*conj B‖ ≤ 3*m^2*d + 3*m*d^2+d^3 := by
  have m0 := (norm_nonneg _).trans ha
  have d0 := (norm_nonneg _).trans hf
  have fbound : ‖F‖ ≤ d+m := by linarith only [norm_le_norm_add_norm_sub' F A,hf,ha]
  have eq : F^2*conj S-A^2*conj B = F^2*conj (S-B)+(F-A)*(F+A)*conj B := by
    rw [map_sub]; ring
  rw [eq]
  apply (norm_add_le ..).trans
  simp only [norm_mul,norm_pow,Complex.norm_conj]
  calc
    _ ≤ (d+m)^2*d+d*((d+m)+m)*m := by
      have plus := (norm_add_le F A).trans (add_le_add fbound ha)
      gcongr
    _ = _ := by ring

private theorem log_cutoff {L : ℝ} (l : 46 ≤ L) {Q : ℕ} (hq : 1≤Q)
    (cut : (Q:ℝ) ≤ 1.1*L^2) : log Q ≤ 0.17*L := by
  have lp : 0 < L := by linarith
  have qp : (0:ℝ) < Q := by exact_mod_cast (show 0<Q by omega)
  have t := log_le_log (by norm_num : (0:ℝ)<(1.1*46^2)^5)
    (by norm_num : (1.1*46^2:ℝ)^5 ≤ (2:ℝ)^56)
  rw [log_pow,log_pow] at t; norm_num only [Nat.cast_ofNat] at t
  have ratio := log_le_sub_one_of_pos (div_pos lp (by norm_num : (0:ℝ)<46))
  have eq : 1.1*L^2 = (1.1*46^2)*(L/46)^2 := by ring
  have z := log_le_log qp cut
  rw [eq,log_mul (by norm_num) (by positivity : (L/46)^2 ≠ 0),log_pow] at z
  norm_num only [Nat.cast_ofNat] at z
  linarith only [t,ratio,z,l,log_two_lt_d9]

theorem summed_replacement {P : ℝ} (hp : 10^20 ≤ P) {Q : ℕ} (hq : 1 ≤ Q)
    (cut : (Q:ℝ) ≤ 1.1*(log P)^2) :
    let L := log P
    let r := L^2/sqrt P
    let m := fun q : ℕ => 1/(q.totient:ℝ)
    let δ := fun q : ℕ => r*((q.totient:ℝ)+13*L)/4
    4*L*(∑ q ∈ Icc 1 Q, (3*(m q)^2*δ q+3*m q*(δ q)^2+(δ q)^3)) < 0.35 := by
  intro L r m δ
  let d := r*(1.1*L^2+13*L)/4
  have l := log_bridge_range hp
  have l0 : 0 ≤ L := (by norm_num : (0:ℝ)≤46).trans l
  have r0 : 0 ≤ r := by dsimp [r]; positivity
  have d0 : 0 ≤ d := by dsimp [d]; positivity
  have mass1 : (∑ q ∈ Icc 1 Q,m q) ≤ 3.1*L := by
    apply (reciprocal_totients Q).trans
    have root : sqrt (2*(Q:ℝ)) ≤ 1.55*L := by
      apply (sqrt_le_iff).mpr
      exact ⟨by positivity,by dsimp [L]; nlinarith only [cut,sq_nonneg (log P)]⟩
    linarith only [root]
  have mass2 : (∑ q ∈ Icc 1 Q,(m q)^2) ≤ 2+0.34*L := by
    have cap := reciprocal_totient_squares Q
    simp only [m,div_pow,one_pow]
    linarith only [cap,log_cutoff l hq cut]
  have point (q : ℕ) (mem : q∈Icc 1 Q) :
      3*(m q)^2*δ q+3*m q*(δ q)^2+(δ q)^3 ≤
        (3*r/4)*(m q+13*L*(m q)^2)+3*d^2*m q+d^3 := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp mem
    have fpos : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr lo
    have fbound : (q.totient:ℝ) ≤ 1.1*L^2 := le_trans
      (by exact_mod_cast ((Nat.totient_le q).trans hi)) cut
    have delta : δ q ≤ d := by dsimp [δ,d]; gcongr
    have δ0 : 0 ≤ δ q := by dsimp [δ]; positivity
    have first : 3*(m q)^2*δ q=(3*r/4)*(m q+13*L*(m q)^2) := by
      dsimp only [m,δ]; field_simp
    rw [first,show 3*m q*(δ q)^2=3*(δ q)^2*m q by ring]
    have m0 : 0 ≤ m q := by dsimp [m]; positivity
    gcongr
  have hsum : (∑ q ∈ Icc 1 Q,(3*(m q)^2*δ q+3*m q*(δ q)^2+(δ q)^3)) ≤
      3*r/4*(3.1*L+13*L*(2+0.34*L))+3*d^2*(3.1*L)+1.1*L^2*d^3 := by
    apply (sum_le_sum point).trans
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    gcongr
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum (by positivity))
    (harmonic_replacement_budget hp)

end PrimeRelations.SignedBridge
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal

theorem progression_dvd {k s b j : ℕ} (range : j<2^k) : b+s*j ∣ progressionProd k s b := by
  induction k generalizing b j with
  | zero =>
    have h : j=0 := by simpa using range
    simp [progressionProd,h]
  | succ k ih =>
    rw [progressionProd]
    by_cases small : j<2^k
    · exact dvd_mul_of_dvd_left (ih small) _
    · have jr : j-2^k<2^k := by rw [pow_succ] at range; omega
      have dec : 2^k+(j-2^k)=j := by omega
      have eq : b+s*j=b+s*2^k+s*(j-2^k) := by
        rw [Nat.add_assoc,← Nat.mul_add,dec]
      rw [eq]
      exact dvd_mul_of_dvd_right (ih jr) _

theorem leaf_dvd_wheel {k b j : ℕ} (range : j<2^k) : wheelLeaf (b+j) ∣ wheelTree k b := by
  induction k generalizing b j with
  | zero =>
    have h : j=0 := by simpa using range
    simp [wheelTree,h]
  | succ k ih =>
    rw [wheelTree]
    by_cases small : j<2^k
    · exact (ih (b:=b) small).trans (Nat.dvd_lcm_left ..)
    · have jr : j-2^k < 2^k := by rw [pow_succ] at range; omega
      rw [show b+j=b+2^k+(j-2^k) by omega]
      exact (ih jr).trans (Nat.dvd_lcm_right ..)

end PrimeRelations.SignedBridge.Moment.Terminal
end
