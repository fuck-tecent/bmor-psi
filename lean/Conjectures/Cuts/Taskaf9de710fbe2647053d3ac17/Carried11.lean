import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried10

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

namespace OuterKronecker
open Finset Words ShiftPack Center AtomTuples BinTransfer CoarseShort BaseSieve BitCore ScalarGuard

noncomputable def PD:ℕ → ℕ → List ℕ → ℕ
  | 0,_,xs =>match xs with | a :: _ =>a | [] =>0
  | fuel+1,st,xs =>
    match xs with
    | [] =>0
    | [x] =>x
    | _ =>
      let half:=Nat.div xs.length 2
      zb (PD fuel st (xs.take half)) fun lo =>
      zb (PD fuel st (xs.drop half)) fun hi =>
      Nat.add lo (Nat.shiftLeft hi (Nat.mul half st))
noncomputable def zdZ (st:ℕ) (xs:List ℕ):ℕ:=PD 8 st xs
noncomputable def zru:∀ fuel st (xs:List ℕ),xs.length ≤ 2^fuel →
    PD fuel st xs = word (2^st) xs.length (fun i =>xs.getD i 0):=by
  intro fuel
  induction fuel with
  | zero =>
    intro st xs hlen
    cases xs with
    | nil =>simp [PD,word]
    | cons a t =>
      cases t with
      | nil =>simp [PD,word]
      | cons _ _ =>simp at hlen
  | succ fuel ih =>
    intro st xs hlen
    match xs with
    | [] =>simp [PD,word]
    | [x] =>simp [PD,word]
    | a :: b :: rest =>
      have hdef:PD (fuel+1) st (a :: b :: rest) =
          zb (PD fuel st ((a :: b :: rest).take ((a :: b :: rest).length/2))) fun lo =>
          zb (PD fuel st ((a :: b :: rest).drop ((a :: b :: rest).length/2))) fun hi =>
          Nat.add lo (Nat.shiftLeft hi (Nat.mul ((a :: b :: rest).length/2) st)):=rfl
      rw [hdef]
      set l:=a :: b :: rest
      set half:=l.length/2
      have hlen_ge:2 ≤ l.length:=by simp [l]
      have ht_len:(l.take half).length = half:=List.length_take_of_le (by omega)
      have hd_len:(l.drop half).length = l.length - half:=List.length_drop
      have VD:2^(fuel+1) = 2^fuel+2^fuel:=by rw [pow_succ',Nat.two_mul]
      have ht_le:(l.take half).length ≤ 2^fuel:=by omega
      have hd_le:(l.drop half).length ≤ 2^fuel:=by omega
      rw [bindN_eq,bindN_eq,ih st (l.take half) ht_le,ih st (l.drop half) hd_le,
        ht_len,hd_len,Zg,ZP,Zh,Nat.shiftLeft_eq,
        Nat.mul_comm half st,pow_mul,Nat.mul_comm _ ((2^st)^half)]
      conv_rhs =>rw [show l.length = half+(l.length - half) by omega,Words.split (2^st) half (l.length - half)]
      refine congrArg₂ (· + ·) (zT fun i hi =>?_) (congrArg ((2^st)^half * ·) (zT fun i hi =>?_))
      · simp only [List.getD,List.getElem?_take_of_lt hi]
      · simp only [List.getD,List.getElem?_drop]
noncomputable def zfK (st:ℕ) (xs:List ℕ) (hlen:xs.length ≤ 256) :
    zdZ st xs = word (2^st) xs.length (fun i =>xs.getD i 0) :=
  zru 8 st xs hlen
noncomputable def EW:ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0,_,QF,m,x =>if Nat.beq m 0 then [] else [Nat.land x QF]
  | fuel+1,st,QF,m,x =>
    if Nat.beq m 0 then []
    else if Nat.beq m 1 then [Nat.land x QF]
    else if Nat.beq m 2 then
      zb x fun x =>[Nat.land x QF,Nat.land (Nat.shiftRight x st) QF]
    else
      let half:=Nat.div m 2
      let sh:=Nat.mul half st
      zb x fun x =>
      zb (Nat.shiftRight x sh) fun hi =>
      zb (Nat.sub x (Nat.shiftLeft hi sh)) fun lo =>
      EW fuel st QF half lo ++ EW fuel st QF (Nat.sub m half) hi
noncomputable def zeg (st QF m:ℕ) (x:ℕ):List ℕ :=
  EW 8 st QF m x
noncomputable def zgb (st ZJ:ℕ) (f:ℕ → ℕ)
    (hlb:ZJ ≤ st) (h0:f 0 < 2^st) :
    [Nat.land (word (2^st) 2 f) (Nat.sub (Nat.shiftLeft 1 ZJ) 1),
     Nat.land (Nat.shiftRight (word (2^st) 2 f) st) (Nat.sub (Nat.shiftLeft 1 ZJ) 1)] =
      (List.range 2).map (fun i =>f i % 2^ZJ):=by
  have hw2:word (2^st) 2 f = f 0+2^st*f 1:=by
    simp only [word,Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,pow_zero,pow_one,Nat.mul_one,Nat.mul_comm]
  have hdvd:2^ZJ ∣ 2^st:=Nat.pow_dvd_pow 2 hlb
  obtain ⟨k,hk⟩:=hdvd
  have hmod0:(f 0+2^st*f 1) % 2^ZJ = f 0 % 2^ZJ:=by
    rw [hk,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have hdiv1:(f 0+2^st*f 1)/2^st = f 1:=by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos st),Nat.div_eq_of_lt h0,Nat.zero_add]
  simp only [hw2,Qy,ZN,ZP,Qv,Nat.one_shiftLeft,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,hmod0,hdiv1]
  rfl
noncomputable def zwt:∀ fuel st ZJ m (f:ℕ → ℕ),
    0 < st → ZJ ≤ st → m ≤ 2^fuel → (∀ i < m,f i < 2^st) →
    EW fuel st (Nat.sub (Nat.shiftLeft 1 ZJ) 1) m (word (2^st) m f) =
      (List.range m).map (fun i =>f i % 2^ZJ):=by
  intro fuel
  induction fuel with
  | zero =>
    intro st ZJ m f hst hlb hm hf
    have hm1:m = 0 ∨ m = 1:=by simp at hm; omega
    rcases hm1 with rfl | rfl
    · simp [EW]
    · simp only [EW,show Nat.beq 1 0 = false from rfl,Bool.false_eq_true,↓reduceIte,
        word,Finset.sum_range_one,pow_zero,Nat.mul_one,
        Qy,ZN,ZP,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,
        List.range_one,List.map_singleton]
  | succ fuel ih =>
    intro st ZJ m f hst hlb hm hf
    unfold EW
    by_cases hm0:m = 0
    · subst hm0; simp
    · have hbn0:Nat.beq m 0 = false:=Bool.eq_false_iff.mpr (fun h =>hm0 (Nat.eq_of_beq_eq_true h))
      rw [hbn0,if_neg Bool.false_ne_true]
      by_cases hm1:m = 1
      · subst hm1
        simp only [Nat.beq_refl,↓reduceIte,word,Finset.sum_range_one,pow_zero,Nat.mul_one,
          Qy,ZN,ZP,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,
          List.range_one,List.map_singleton]
      · have hbn1:Nat.beq m 1 = false:=Bool.eq_false_iff.mpr (fun h =>hm1 (Nat.eq_of_beq_eq_true h))
        rw [hbn1,if_neg Bool.false_ne_true]
        by_cases hm2:m = 2
        · subst hm2
          simp only [Nat.beq_refl,↓reduceIte,bindN_eq]
          exact zgb st ZJ f hlb (hf 0 (by decide))
        · have hbn2:Nat.beq m 2 = false:=Bool.eq_false_iff.mpr (fun h =>hm2 (Nat.eq_of_beq_eq_true h))
          rw [hbn2,if_neg Bool.false_ne_true]
          dsimp only
          rw [bindN_eq,bindN_eq,bindN_eq,KH]
          set half:=m/2
          have VD:2^(fuel+1) = 2^fuel+2^fuel:=by rw [pow_succ',Nat.two_mul]
          have h_half_pos:1 ≤ half:=by omega
          have h_half_le:half ≤ 2^fuel:=by omega
          have h_rem_le:m - half ≤ 2^fuel:=by omega
          have h_rem_pos:1 ≤ m - half:=by omega
          have hsplit:word (2^st) m f =
              word (2^st) half f+(2^st)^half*word (2^st) (m - half) (fun j =>f (half+j)):=by
            conv_lhs =>rw [show m = half+(m - half) by omega,Words.split]
          have hlo_lt:=QD (2^st) half f (Nat.two_pow_pos st) (fun i hi =>hf i (by omega))
          have hsh_eq:Nat.mul half st = st*half:=Nat.mul_comm half st
          have hhi:Nat.shiftRight (word (2^st) m f) (Nat.mul half st) =
              word (2^st) (m - half) (fun j =>f (half+j)):=by
            rw [Qv,hsh_eq,Nat.shiftRight_eq_div_pow,pow_mul,hsplit,
              Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos st)),
              Nat.div_eq_of_lt hlo_lt,Nat.zero_add]
          have hlo:Nat.sub (word (2^st) m f) (Nat.shiftLeft (word (2^st) (m - half) (fun j =>f (half+j))) (Nat.mul half st)) =
              word (2^st) half f:=by
            rw [ZN,ZP,hsh_eq,Nat.shiftLeft_eq,pow_mul,
              Nat.mul_comm _ ((2^st)^half),hsplit,Nat.add_sub_cancel]
          rw [hhi,hlo,show Nat.sub m half = m - half from rfl,
            ih st ZJ half f hst hlb h_half_le (fun i hi =>hf i (by omega)),
            ih st ZJ (m - half) (fun j =>f (half+j)) hst hlb h_rem_le (fun j hj =>hf (half+j) (by omega))]
          conv_rhs =>rw [show m = half+(m - half) by omega,List.range_add,List.map_append,List.map_map]
          rfl
noncomputable def zwu (st ZJ m:ℕ) (f:ℕ → ℕ)
    (hst:0 < st) (hlb:ZJ ≤ st) (hm:m ≤ 256) (hf:∀ i < m,f i < 2^st) :
    zeg st (Nat.sub (Nat.shiftLeft 1 ZJ) 1) m (word (2^st) m f) =
      (List.range m).map (fun i =>f i % 2^ZJ) :=
  zwt 8 st ZJ m f hst hlb hm hf
noncomputable def zk5 {a b:ℕ} (h:b ≤ a) :
    Nat.shiftRight (Nat.sub (Nat.shiftLeft 1 a) 1) b = Nat.sub (Nat.shiftLeft 1 (Nat.sub a b)) 1:=by
  simp only [Qv,ZN,ZP,Nat.one_shiftLeft]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one,decide_eq_decide]
  omega
noncomputable def Ff:ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0,_,_,_,_,_ =>[]
  | fuel+1,half,st,m,YV,Vm =>
    if Nat.blt half m then
      let sh:=Nat.mul half st
      zb (Nat.shiftRight Vm (Nat.sub YV sh)) fun mask =>
      (half,sh,mask) :: Ff fuel (Nat.div half 2) st m sh mask
    else
      Ff fuel (Nat.div half 2) st m YV Vm
noncomputable def FT (st m YV Vm:ℕ):List (ℕ × ℕ × ℕ) :=
  Ff 7 128 st m YV Vm
noncomputable def zcW (st:ℕ):ℕ → List (ℕ × ℕ × ℕ) → Prop
  | 0,[] =>True
  | k+1,(h,sh,mask) :: rest =>
    h = 2^(k+1) ∧ sh = h*st ∧ mask = 2^sh - 1 ∧ zcW st k rest
  | _,_ =>False
noncomputable def zrd:∀ fuel st m YV,
    2^fuel < m → (fuel = 0 ∨ 2^fuel*st ≤ YV) →
    zcW st fuel (Ff fuel (2^fuel) st m YV (Nat.sub (Nat.shiftLeft 1 YV) 1)):=by
  intro fuel
  induction fuel with
  | zero =>intro _ _ _ _ _; trivial
  | succ k ih =>
    intro st m YV hlt hle
    have hle':2^(k+1)*st ≤ YV:=hle.resolve_left (Nat.succ_ne_zero k)
    have hblt:Nat.blt (2^(k+1)) m = true:=Nat.blt_eq.mpr hlt
    unfold Ff
    rw [hblt,if_pos rfl,bindN_eq]
    have hsh:Nat.mul (2^(k+1)) st = 2^(k+1)*st:=rfl
    have hshr:Nat.shiftRight (Nat.sub (Nat.shiftLeft 1 YV) 1) (Nat.sub YV (2^(k+1)*st)) =
        Nat.sub (Nat.shiftLeft 1 (2^(k+1)*st)) 1:=by
      have hsub_le:Nat.sub YV (2^(k+1)*st) ≤ YV:=Nat.sub_le _ _
      rw [zk5 hsub_le,show Nat.sub YV (Nat.sub YV (2^(k+1)*st)) = 2^(k+1)*st by
        change YV - (YV - 2^(k+1)*st) = _; omega]
    have YW:Nat.div (2^(k+1)) 2 = 2^k:=by
      change 2^(k+1)/2 = 2^k; rw [pow_succ,Nat.mul_div_cancel _ (by decide)]
    rw [hsh,hshr,YW]
    refine ⟨rfl,rfl,by simp [ZN,ZP,Nat.one_shiftLeft],?_⟩
    have h2k_lt:2^k < m:=lt_trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)) hlt
    have h2k_le:2^k*st ≤ 2^(k+1)*st:=Nat.mul_le_mul_right st (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
    exact ih st m (2^(k+1)*st) h2k_lt (Or.inr h2k_le)
noncomputable def zre:∀ fuel st m YV,
    m ≤ 2^(fuel+1) → m*st ≤ YV →
    ∃ k,m ≤ 2^(k+1) ∧ zcW st k (Ff fuel (2^fuel) st m YV (Nat.sub (Nat.shiftLeft 1 YV) 1)):=by
  intro fuel
  induction fuel with
  | zero =>
    intro st m YV hm _
    exact ⟨0,hm,trivial⟩
  | succ k ih =>
    intro st m YV hm htot
    by_cases hlt:2^(k+1) < m
    · exact ⟨k+1,hm,zrd (k+1) st m YV hlt (Or.inr ((Nat.mul_le_mul_right st (le_of_lt hlt)).trans htot))⟩
    · have hblt:Nat.blt (2^(k+1)) m = false:=by
        cases h:Nat.blt (2^(k+1)) m
        · rfl
        · exact absurd (Nat.blt_eq.mp h) hlt
      unfold Ff
      rw [hblt,if_neg Bool.false_ne_true]
      have YW:Nat.div (2^(k+1)) 2 = 2^k:=by
        change 2^(k+1)/2 = 2^k; rw [pow_succ,Nat.mul_div_cancel _ (by decide)]
      rw [YW]
      exact ih st m YV (by omega) htot
noncomputable def Fs (st QF:ℕ):List (ℕ × ℕ × ℕ) → ℕ → ℕ → List ℕ
  | [],m,x =>
    if Nat.beq m 0 then []
    else if Nat.beq m 1 then [Nat.land x QF]
    else zb x fun x =>[Nat.land x QF,Nat.land (Nat.shiftRight x st) QF]
  | (half,sh,mask) :: rest,m,x =>
    if Nat.beq m 0 then []
    else if Nat.beq m 1 then [Nat.land x QF]
    else if Nat.beq m 2 then
      zb x fun x =>[Nat.land x QF,Nat.land (Nat.shiftRight x st) QF]
    else if Nat.ble m half then Fs st QF rest m x
    else
      zb x fun x =>
      zb (Nat.land x mask) fun lo =>
      zb (Nat.shiftRight x sh) fun hi =>
      Fs st QF rest half lo ++ Fs st QF rest (Nat.sub m half) hi
noncomputable def zlj:∀ k ms st ZJ m (f:ℕ → ℕ),
    0 < st → ZJ ≤ st → m ≤ 2^(k+1) → zcW st k ms → (∀ i < m,f i < 2^st) →
    Fs st (Nat.sub (Nat.shiftLeft 1 ZJ) 1) ms m (word (2^st) m f) =
      (List.range m).map (fun i =>f i % 2^ZJ):=by
  intro k
  induction k with
  | zero =>
    intro ms st ZJ m f hst hlb hm hms hf
    cases ms with
    | cons _ _ =>exact False.elim hms
    | nil =>
      unfold Fs
      have hm2:m = 0 ∨ m = 1 ∨ m = 2:=by simp at hm; omega
      rcases hm2 with rfl | rfl | rfl
      · simp
      · simp only [show Nat.beq 1 0 = false from rfl,Nat.beq_refl,Bool.false_eq_true,↓reduceIte,
          word,Finset.sum_range_one,pow_zero,Nat.mul_one,
          Qy,ZN,ZP,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,
          List.range_one,List.map_singleton]
      · simp only [show Nat.beq 2 0 = false from rfl,show Nat.beq 2 1 = false from rfl,
          Bool.false_eq_true,↓reduceIte,bindN_eq]
        exact zgb st ZJ f hlb (hf 0 (by decide))
  | succ k ih =>
    intro ms st ZJ m f hst hlb hm hms hf
    cases ms with
    | nil =>exact False.elim hms
    | cons p rest =>
      rcases p with ⟨half,sh,mask⟩
      obtain ⟨rfl,rfl,rfl,hrest⟩:=hms
      unfold Fs
      by_cases hm0:m = 0
      · subst hm0; simp
      · have hbn0:Nat.beq m 0 = false:=Bool.eq_false_iff.mpr (fun h =>hm0 (Nat.eq_of_beq_eq_true h))
        rw [hbn0,if_neg Bool.false_ne_true]
        by_cases hm1:m = 1
        · subst hm1
          simp only [Nat.beq_refl,↓reduceIte,word,Finset.sum_range_one,pow_zero,Nat.mul_one,
            Qy,ZN,ZP,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,
            List.range_one,List.map_singleton]
        · have hbn1:Nat.beq m 1 = false:=Bool.eq_false_iff.mpr (fun h =>hm1 (Nat.eq_of_beq_eq_true h))
          rw [hbn1,if_neg Bool.false_ne_true]
          by_cases hm2:m = 2
          · subst hm2
            simp only [Nat.beq_refl,↓reduceIte,bindN_eq]
            exact zgb st ZJ f hlb (hf 0 (by decide))
          · have hbn2:Nat.beq m 2 = false:=Bool.eq_false_iff.mpr (fun h =>hm2 (Nat.eq_of_beq_eq_true h))
            rw [hbn2,if_neg Bool.false_ne_true]
            by_cases hle:m ≤ 2^(k+1)
            · have hble:Nat.ble m (2^(k+1)) = true:=Nat.ble_eq.mpr hle
              rw [hble,if_pos rfl]
              exact ih rest st ZJ m f hst hlb hle hrest hf
            · have hble:Nat.ble m (2^(k+1)) = false:=by
                cases h:Nat.ble m (2^(k+1))
                · rfl
                · exact absurd (Nat.ble_eq.mp h) hle
              rw [hble,if_neg Bool.false_ne_true]
              rw [bindN_eq,bindN_eq,bindN_eq]
              set half:=2^(k+1)
              have VD:2^(k+2) = half+half:=by
                change 2^(k+1+1) = 2^(k+1)+2^(k+1); rw [pow_succ',Nat.two_mul]
              have h_rem_le:m - half ≤ 2^(k+1):=by omega
              have hsplit:word (2^st) m f =
                  word (2^st) half f+(2^st)^half*word (2^st) (m - half) (fun j =>f (half+j)):=by
                conv_lhs =>rw [show m = half+(m - half) by omega,Words.split]
              have hlo_lt:=QD (2^st) half f (Nat.two_pow_pos st) (fun i hi =>hf i (by omega))
              have hsh_eq:half*st = st*half:=Nat.mul_comm half st
              have hlo:Nat.land (word (2^st) m f) (2^(half*st) - 1) = word (2^st) half f:=by
                rw [Qy,Nat.and_two_pow_sub_one_eq_mod,hsh_eq,pow_mul,hsplit,
                  Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlo_lt]
              have hhi:Nat.shiftRight (word (2^st) m f) (half*st) =
                  word (2^st) (m - half) (fun j =>f (half+j)):=by
                rw [Qv,hsh_eq,Nat.shiftRight_eq_div_pow,pow_mul,hsplit,
                  Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos st)),
                  Nat.div_eq_of_lt hlo_lt,Nat.zero_add]
              rw [hlo,hhi,show Nat.sub m half = m - half from rfl,
                ih rest st ZJ half f hst hlb le_rfl hrest (fun i hi =>hf i (by omega)),
                ih rest st ZJ (m - half) (fun j =>f (half+j)) hst hlb h_rem_le hrest (fun j hj =>hf (half+j) (by omega))]
              conv_rhs =>rw [show m = half+(m - half) by omega,List.range_add,List.map_append,List.map_map]
              rfl
noncomputable def zct:ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ =>0
  | fuel+1,st,m,blk =>
    if Nat.beq m 0 then 0
    else if Nat.beq m 1 then blk
    else
      let half:=Nat.div m 2
      zb (zct fuel st half blk) fun lo =>
      zb (Nat.add lo (Nat.shiftLeft lo (Nat.mul half st))) fun dbl =>
      if Nat.beq (Nat.mod m 2) 0 then dbl
      else Nat.add dbl (Nat.shiftLeft blk (Nat.mul (Nat.mul 2 half) st))
noncomputable def zkW (st m blk:ℕ):ℕ:=zct 8 st m blk
noncomputable def zsk:∀ fuel st m blk,m < 2^fuel →
    zct fuel st m blk = word (2^st) m (fun _ =>blk):=by
  intro fuel
  induction fuel with
  | zero =>
    intro st m blk hm
    have hm0:m = 0:=by simp at hm; omega
    subst hm0; simp [zct,word]
  | succ fuel ih =>
    intro st m blk hm
    unfold zct
    by_cases hm0:m = 0
    · subst hm0; simp [word]
    · have hbn0:Nat.beq m 0 = false:=Bool.eq_false_iff.mpr (fun h =>hm0 (Nat.eq_of_beq_eq_true h))
      rw [hbn0,if_neg Bool.false_ne_true]
      by_cases hm1:m = 1
      · subst hm1; simp [word]
      · have hbn1:Nat.beq m 1 = false:=Bool.eq_false_iff.mpr (fun h =>hm1 (Nat.eq_of_beq_eq_true h))
        rw [hbn1,if_neg Bool.false_ne_true]
        dsimp only
        rw [bindN_eq,bindN_eq,KH]
        set half:=m/2
        have VD:2^(fuel+1) = 2^fuel+2^fuel:=by rw [pow_succ',Nat.two_mul]
        have hh_lt:half < 2^fuel:=by omega
        rw [ih st half blk hh_lt]
        have hdbl:Nat.add (word (2^st) half (fun _ =>blk))
            (Nat.shiftLeft (word (2^st) half (fun _ =>blk)) (Nat.mul half st)) =
            word (2^st) (2*half) (fun _ =>blk):=by
          rw [Zg,ZP,Zh,Nat.shiftLeft_eq,Nat.mul_comm half st,pow_mul,
            Nat.mul_comm _ ((2^st)^half),show 2*half = half+half by omega,Words.split]
        rw [hdbl]
        by_cases hev:m % 2 = 0
        · have hbm:Nat.beq (Nat.mod m 2) 0 = true:=zdU.mpr hev
          rw [hbm,if_pos rfl,show 2*half = m by omega]
        · have hbm:Nat.beq (Nat.mod m 2) 0 = false:=Bool.eq_false_iff.mpr (fun h =>hev (Nat.eq_of_beq_eq_true h))
          rw [hbm,if_neg Bool.false_ne_true,Zg,ZP,Zh,Zh,
            Nat.shiftLeft_eq,Nat.mul_comm (2*half) st,pow_mul,
            show m = 2*half+1 by omega,Words.split (2^st) (2*half) 1]
          simp [word,Nat.mul_comm]
noncomputable def zsl (st m blk:ℕ) (hm:m < 256) :
    zkW st m blk = word (2^st) m (fun _ =>blk) :=
  zsk 8 st m blk hm
noncomputable def Vj (st M N:ℕ) (f:ℕ → ℕ → ℕ):ℕ :=
  word (2^((2*N - 1)*st)) M (fun i =>word (2^st) N (fun j =>f i j))
noncomputable def JW (st M N:ℕ) (f:ℕ → ℕ → ℕ):ℕ :=
  word (2^((2*N - 1)*st)) M (fun i =>word (2^st) (2*N - 1) (fun j =>f i j))
noncomputable def Vt (st M N:ℕ) (F:ℕ → ℕ → ℕ):ℕ :=
  word (2^((2*N - 1)*st)) (2*M) (fun r =>word (2^st) (2*N - 1) (fun c =>F r c))
noncomputable def Z6 (M N:ℕ) (A B:ℕ → ℕ → ℕ) (r c:ℕ):ℕ :=
  ∑ i1 ∈ range M,∑ i2 ∈ range M,
    if i1+i2 = r then
      ∑ j1 ∈ range N,∑ j2 ∈ range N,if j1+j2 = c then A i1 j1*B i2 j2 else 0
    else 0
noncomputable def EH (st N:ℕ):ℕ → List ℕ → List ℕ
  | 0,_ =>[]
  | r+1,ys =>zdZ st (ys.take N) :: EH st N r (ys.drop N)
noncomputable def Yi (st M N:ℕ) (xs:List ℕ):ℕ :=
  if Nat.beq N 1 then zdZ st (xs.take M)
  else
    let P:=Nat.sub (Nat.mul 2 N) 1
    zdZ (Nat.mul P st) (EH st N M xs)
noncomputable def KL (st QF M N:ℕ) (ms:List (ℕ × ℕ × ℕ)) (x:ℕ):List ℕ :=
  if Nat.beq N 1 then Fs st QF ms M x
  else
    let P:=Nat.sub (Nat.mul 2 N) 1
    let blkMask:=Nat.sub (Nat.shiftLeft 1 (Nat.mul N st)) 1
    let blocks:=Fs (Nat.mul P st) blkMask ms M x
    (blocks.map (zeg st QF N)).flatten
noncomputable def Fu (st M N:ℕ):ℕ :=
  if Nat.beq N 1 then 0
  else
    let P:=Nat.sub (Nat.mul 2 N) 1
    zb (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.sub N 1) st)) 1) (Nat.mul N st)) fun hiBlk =>
    zkW (Nat.mul P st) M hiBlk
noncomputable def Pj (N nSt J3 u v:ℕ):ℕ :=
  if Nat.beq N 1 then u
  else Nat.add u (Nat.shiftRight (Nat.land v J3) nSt)
noncomputable def Iv (st M N Vm wrapMask x:ℕ):ℕ :=
  let P:=Nat.sub (Nat.mul 2 N) 1
  let YV:=Nat.mul (Nat.mul M P) st
  let nSt:=Nat.mul N st
  zb x fun x =>
  zb (Nat.add (Nat.land x Vm) (Nat.shiftRight x YV)) fun w1 =>
  Pj N nSt wrapMask w1 w1
noncomputable def zkh (st N M:ℕ) (xs:List ℕ) :
    (EH st N M xs).length = M:=by
  induction M generalizing xs with
  | zero =>rfl
  | succ M ih =>simp [EH,ih]
noncomputable def zrp (st N M:ℕ) (xs:List ℕ) (hN:N ≤ 256) (FK:M*N ≤ xs.length) :
    ∀ i < M,(EH st N M xs).getD i 0 = word (2^st) N (fun j =>xs.getD (i*N+j) 0):=by
  induction M generalizing xs with
  | zero =>intro i hi; omega
  | succ M ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [EH,List.getD,List.getElem?_cons_zero,Option.getD_some,Nat.zero_mul,Nat.zero_add]
      have htlen:(xs.take N).length = N:=List.length_take_of_le (by nlinarith)
      rw [zfK st (xs.take N) (by omega),htlen]
      refine zT fun j hj =>?_
      simp only [List.getD,List.getElem?_take_of_lt hj]
    | succ i =>
      simp only [EH,List.getD,List.getElem?_cons_succ]
      have hdlen:M*N ≤ (xs.drop N).length:=by
        rw [List.length_drop]; rw [Nat.add_mul,Nat.one_mul] at FK; omega
      have hrec:=ih (xs.drop N) hdlen i (by omega)
      dsimp only [List.getD] at hrec
      rw [hrec]
      refine zT fun j _ =>?_
      simp only [List.getD,List.getElem?_drop]
      congr 1; rw [Nat.add_mul,Nat.one_mul]; ring
noncomputable def zdY (st M N:ℕ) (xs:List ℕ) (hM:M ≤ 256) (hN:N ≤ 256) (FK:M*N ≤ xs.length) :
    Yi st M N xs = Vj st M N (fun i j =>xs.getD (i*N+j) 0):=by
  unfold Yi Vj
  by_cases hN1:N = 1
  · subst hN1
    simp only [Nat.beq_refl,↓reduceIte]
    have htlen:(xs.take M).length = M:=List.length_take_of_le (by simpa using FK)
    rw [zfK st (xs.take M) (by omega),htlen]
    change word (2^st) M _ = word (2^((2*1 - 1)*st)) M (fun i =>word (2^st) 1 (fun j =>xs.getD (i*1+j) 0))
    rw [show (2*1 - 1)*st = st by omega]
    refine zT fun i hi =>?_
    simp only [word,Finset.sum_range_one,pow_zero,Nat.mul_one,Nat.add_zero,List.getD,List.getElem?_take_of_lt hi]
  · have hbn1:Nat.beq N 1 = false:=Bool.eq_false_iff.mpr (fun h =>hN1 (Nat.eq_of_beq_eq_true h))
    rw [hbn1,if_neg Bool.false_ne_true]
    rw [zfK _ _ (by rw [zkh]; exact hM),zkh]
    refine zT fun i hi =>zrp st N M xs hN FK i hi
noncomputable def zbf (st M N:ℕ) (hN:1 ≤ N) (A B:ℕ → ℕ → ℕ) :
    Vj st M N A*Vj st M N B = Vt st M N (Z6 M N A B):=by
  unfold Vj Vt Z6 word
  set P:=2*N - 1
  have hinner:∀ i1 i2,
      (∑ j1 ∈ range N,A i1 j1*(2^st)^j1)*(∑ j2 ∈ range N,B i2 j2*(2^st)^j2) =
      ∑ c ∈ range P,(∑ j1 ∈ range N,∑ j2 ∈ range N,if j1+j2 = c then A i1 j1*B i2 j2 else 0)*(2^st)^c:=by
    intro i1 i2
    rw [Finset.sum_mul_sum]
    conv_rhs =>
      arg 2; ext c
      rw [Finset.sum_mul]
      arg 2; ext j1
      rw [Finset.sum_mul]
    conv_rhs =>rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j1 hj1 =>?_
    conv_rhs =>rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j2 hj2 =>?_
    have hj1lt:=Finset.mem_range.mp hj1
    have hj2lt:=Finset.mem_range.mp hj2
    have hmem:j1+j2 ∈ range P:=Finset.mem_range.mpr (by omega)
    symm
    rw [Finset.sum_eq_single (j1+j2)]
    · rw [if_pos rfl,pow_add]; ring
    · intro c _ hc; rw [if_neg (Ne.symm hc),Nat.zero_mul]
    · intro hnot; exact absurd hmem hnot
  rw [Finset.sum_mul_sum]
  have U9:(∑ i1 ∈ range M,∑ i2 ∈ range M,
      (∑ j1 ∈ range N,A i1 j1*(2^st)^j1)*(2^(P*st))^i1 *
      ((∑ j2 ∈ range N,B i2 j2*(2^st)^j2)*(2^(P*st))^i2)) =
      ∑ i1 ∈ range M,∑ i2 ∈ range M,
        (∑ c ∈ range P,(∑ j1 ∈ range N,∑ j2 ∈ range N,if j1+j2 = c then A i1 j1*B i2 j2 else 0)*(2^st)^c) *
        (2^(P*st))^(i1+i2):=by
    refine Finset.sum_congr rfl fun i1 _ =>Finset.sum_congr rfl fun i2 _ =>?_
    rw [← hinner i1 i2,pow_add]; ring
  rw [U9]
  have hpull:∀ r,
      (∑ c ∈ range P,
        (∑ i1 ∈ range M,∑ i2 ∈ range M,
          if i1+i2 = r then ∑ j1 ∈ range N,∑ j2 ∈ range N,if j1+j2 = c then A i1 j1*B i2 j2 else 0 else 0) *
        (2^st)^c)*(2^(P*st))^r =
      ∑ i1 ∈ range M,∑ i2 ∈ range M,
        if i1+i2 = r then
          (∑ c ∈ range P,(∑ j1 ∈ range N,∑ j2 ∈ range N,if j1+j2 = c then A i1 j1*B i2 j2 else 0)*(2^st)^c) *
          (2^(P*st))^r
        else 0:=by
    intro r
    rw [Finset.sum_mul]
    conv_lhs =>
      arg 2; ext c
      rw [Finset.sum_mul,Finset.sum_mul]
      arg 2; ext i1
      rw [Finset.sum_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i1 _ =>?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i2 _ =>?_
    by_cases h:i1+i2 = r
    · rw [if_pos h,Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ =>?_
      rw [if_pos h]
    · rw [if_neg h]
      apply Finset.sum_eq_zero; intro c _
      rw [if_neg h,Nat.zero_mul,Nat.zero_mul]
  conv_rhs =>
    arg 2; ext r
    rw [hpull r]
  conv_rhs =>rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i1 hi1 =>?_
  conv_rhs =>rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i2 hi2 =>?_
  have hi1lt:=Finset.mem_range.mp hi1
  have hi2lt:=Finset.mem_range.mp hi2
  symm
  rw [Finset.sum_eq_single (i1+i2)]
  · rw [if_pos rfl]
  · intro r _ hr; rw [if_neg (Ne.symm hr)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
noncomputable def zd0 (st M N:ℕ) (F G:ℕ → ℕ → ℕ) :
    Vt st M N F+Vt st M N G = Vt st M N (fun r c =>F r c+G r c):=by
  unfold Vt
  rw [Z2]
  exact zT fun r _ =>Z2 _ _ _ _
noncomputable def Uv (st M N:ℕ) (F G:ℕ → ℕ → ℕ) :
    JW st M N F+JW st M N G = JW st M N (fun i c =>F i c+G i c):=by
  unfold JW
  rw [Z2]
  exact zT fun i _ =>Z2 _ _ _ _
noncomputable def UK {st M N:ℕ} (F:ℕ → ℕ → ℕ)
    (YX:∀ r < 2*M,∀ c < 2*N - 1,F r c < 2^st) :
    let P:=Nat.sub (Nat.mul 2 N) 1
    let YV:=Nat.mul (Nat.mul M P) st
    Nat.land (Vt st M N F) (Nat.sub (Nat.shiftLeft 1 YV) 1) = JW st M N (fun i c =>F i c) ∧
    Nat.shiftRight (Vt st M N F) YV = JW st M N (fun i c =>F (M+i) c):=by
  set P:=2*N - 1
  have hblk:∀ r < 2*M,word (2^st) P (fun c =>F r c) < 2^(P*st):=fun r hr =>by
    rw [Nat.mul_comm P st,pow_mul]
    exact QD (2^st) P _ (Nat.two_pow_pos st) (YX r hr)
  have hsplit:Vt st M N F =
      JW st M N (fun i c =>F i c)+(2^(P*st))^M*JW st M N (fun i c =>F (M+i) c):=by
    unfold Vt JW
    rw [show 2*M = M+M by omega,Words.split]
  have hlo_lt:JW st M N (fun i c =>F i c) < (2^(P*st))^M :=
    QD (2^(P*st)) M _ (Nat.two_pow_pos _) (fun i hi =>hblk i (by omega))
  have hpow_tot:2^(M*P*st) = (2^(P*st))^M:=by
    rw [← pow_mul]; congr 1; ring
  dsimp only
  simp only [Qy,ZN,ZP,Zh,Qv,Nat.one_shiftLeft,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  change (Vt st M N F) % 2^(M*P*st) = _ ∧ (Vt st M N F)/2^(M*P*st) = _
  rw [hpow_tot,hsplit]
  refine ⟨?_,?_⟩
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlo_lt]
  · rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos _)),Nat.div_eq_of_lt hlo_lt,Nat.zero_add]
noncomputable def znN {st M N:ℕ}
    (hst:0 < st) (hN:1 ≤ N) (Jl:M < 256)
    (U V:ℕ → ℕ → ℕ)
    (hUV:∀ i < M,∀ c < 2*N - 1,U i c < 2^st ∧ V i c < 2^st) :
    Pj N (Nat.mul N st) (Fu st M N)
      (JW st M N U) (JW st M N V) =
      JW st M N (fun i c =>U i c+(if c < N - 1 then V i (N+c) else 0)):=by
  by_cases hN1:N = 1
  · subst hN1
    unfold Pj
    simp only [Nat.beq_refl,↓reduceIte,Nat.sub_self,Nat.not_lt_zero,Nat.add_zero]
  · have hbn1:Nat.beq N 1 = false:=Bool.eq_false_iff.mpr (fun h =>hN1 (Nat.eq_of_beq_eq_true h))
    set P:=2*N - 1
    have Ej:0 < P:=by omega
    have zbR:0 < P*st:=Nat.mul_pos Ej hst
    have hwrap:Nat.shiftRight (Nat.land (JW st M N V) (Fu st M N)) (Nat.mul N st) =
        JW st M N (fun i c =>if c < N - 1 then V i (N+c) else 0):=by
      unfold Fu JW
      rw [hbn1,if_neg Bool.false_ne_true,bindN_eq,zsl _ M _ Jl]
      have zpO:∀ i < M,word (2^st) P (V i) < 2^(P*st):=fun i hi =>by
        rw [Nat.mul_comm P st,pow_mul]
        exact QD (2^st) P _ (Nat.two_pow_pos st) (fun c hc =>(hUV i hi c hc).2)
      have hhi_lt:(2^((N - 1)*st) - 1) <<< (N*st) < 2^(P*st):=by
        rw [Nat.shiftLeft_eq]
        have h1:2^((N - 1)*st) - 1 < 2^((N - 1)*st):=Nat.sub_lt (Nat.two_pow_pos _) (by decide)
        have h2:=Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos (N*st))
        rw [← pow_add,show (N - 1)*st+N*st = P*st by
          have:N - 1+N = P:=by omega
          rw [← Nat.add_mul,this]] at h2
        exact h2
      have hland_blk:∀ i < M,
          (word (2^st) P (V i)) &&& ((2^((N - 1)*st) - 1) <<< (N*st)) =
            word (2^st) (N - 1) (fun j =>V i (N+j))*2^(N*st):=by
        intro i hi
        have hsp:word (2^st) P (V i) =
            word (2^st) N (V i)+word (2^st) (N - 1) (fun j =>V i (N+j))*2^(N*st):=by
          rw [show P = N+(N - 1) by omega,Words.split,Nat.mul_comm N st,pow_mul,Nat.mul_comm]
        have hlo_lt:word (2^st) N (V i) < 2^(N*st):=by
          rw [Nat.mul_comm N st,pow_mul]
          exact QD (2^st) N _ (Nat.two_pow_pos st) (fun j hj =>(hUV i hi j (by omega)).2)
        have hhi_blk_lt:word (2^st) (N - 1) (fun j =>V i (N+j)) < 2^((N - 1)*st):=by
          rw [Nat.mul_comm (N - 1) st,pow_mul]
          exact QD (2^st) (N - 1) _ (Nat.two_pow_pos st) (fun j hj =>(hUV i hi (N+j) (by omega)).2)
        apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
          ← Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
        by_cases hb:N*st ≤ b
        · rw [decide_eq_true hb,Bool.true_and,Bool.true_and]
          have htb_sp:(word (2^st) P (V i)).testBit b =
              (word (2^st) (N - 1) (fun j =>V i (N+j))).testBit (b - N*st):=by
            rw [hsp,Nat.testBit,Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
              show b = N*st+(b - N*st) by omega,pow_add,← Nat.div_div_eq_div_mul,
              Nat.add_mul_div_right _ _ (Nat.two_pow_pos (N*st)),Nat.div_eq_of_lt hlo_lt,Nat.zero_add,
              Nat.add_sub_cancel_left]
          rw [htb_sp]
          by_cases hb2:b - N*st < (N - 1)*st
          · rw [decide_eq_true hb2,Bool.and_true]
          · rw [decide_eq_false hb2,Bool.and_false]
            exact (Nat.testBit_lt_two_pow (hhi_blk_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
        · rw [decide_eq_false hb,Bool.false_and,Bool.and_false,Bool.false_and]
      have hland:Nat.land (word (2^(P*st)) M (fun i =>word (2^st) P (V i)))
          (word (2^(P*st)) M (fun _ =>(2^((N - 1)*st) - 1) <<< (N*st))) =
          word (2^(P*st)) M (fun i =>word (2^st) (N - 1) (fun j =>V i (N+j)))*2^(N*st):=by
        rw [Qy,ZQ]
        apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.testBit_and,QI zbR _ zpO,
          QI zbR _ (fun _ _ =>hhi_lt),
          QI zbR _ (fun i hi =>by
            have h1:word (2^st) (N - 1) (fun j =>V i (N+j)) < 2^((N - 1)*st):=by
              rw [Nat.mul_comm (N - 1) st,pow_mul]
              exact QD (2^st) (N - 1) _ (Nat.two_pow_pos st) (fun j hj =>(hUV i hi (N+j) (by omega)).2)
            have h2:=Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos (N*st))
            rwa [← pow_add,show (N - 1)*st+N*st = P*st by
              have:N - 1+N = P:=by omega
              rw [← Nat.add_mul,this]] at h2)]
        by_cases hlt:b/(P*st) < M
        · rw [decide_eq_true hlt,Bool.true_and,Bool.true_and,Bool.true_and,← Nat.testBit_and]
          exact congrArg (fun x =>x.testBit (b % (P*st))) (hland_blk (b/(P*st)) hlt)
        · simp [hlt]
      simp only [Zh,ZN,ZP,Nat.one_shiftLeft]
      change Nat.shiftRight (Nat.land (word (2^(P*st)) M (fun i =>word (2^st) P (V i)))
          (word (2^(P*st)) M (fun _ =>(2^((N - 1)*st) - 1) <<< (N*st)))) (N*st) = _
      rw [hland,Qv,Nat.shiftRight_eq_div_pow,
        Nat.mul_div_cancel _ (Nat.two_pow_pos (N*st))]
      refine zT fun i _ =>?_
      rw [Z9 (by omega:N - 1 ≤ P)]
    unfold Pj
    rw [hbn1,if_neg Bool.false_ne_true,hwrap,Zg,Uv]
noncomputable def zul (m n:ℕ):((List.range m).map (fun _ =>n)).sum = m*n:=by
  induction m with
  | zero =>simp
  | succ m ih =>rw [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,ih,Nat.succ_mul]
noncomputable def zcb {M N st ZJ:ℕ}
    (hM:1 ≤ M) (hN:1 ≤ N) (hlb:ZJ ≤ st) :
    let P:=Nat.sub (Nat.mul 2 N) 1
    let YV:=Nat.mul (Nat.mul M P) st
    Nat.shiftRight (Nat.sub (Nat.shiftLeft 1 YV) 1) (Nat.sub YV ZJ) =
      Nat.sub (Nat.shiftLeft 1 ZJ) 1:=by
  dsimp only
  have hle:ZJ ≤ Nat.mul (Nat.mul M (Nat.sub (Nat.mul 2 N) 1)) st:=by
    have hP:1 ≤ 2*N - 1:=by omega
    have h1:1 ≤ M*(2*N - 1):=Nat.mul_pos (by omega) hP
    exact hlb.trans (Nat.le_mul_of_pos_left st h1)
  have hsub_le:Nat.sub (Nat.mul (Nat.mul M (Nat.sub (Nat.mul 2 N) 1)) st) ZJ ≤
      Nat.mul (Nat.mul M (Nat.sub (Nat.mul 2 N) 1)) st:=Nat.sub_le _ _
  rw [zk5 hsub_le,show Nat.sub (Nat.mul (Nat.mul M (Nat.sub (Nat.mul 2 N) 1)) st)
    (Nat.sub (Nat.mul (Nat.mul M (Nat.sub (Nat.mul 2 N) 1)) st) ZJ) = ZJ by
    change _ - (_ - ZJ) = ZJ; omega]
noncomputable def zws {st ZJ M N:ℕ}
    (hst:0 < st) (hlb:ZJ ≤ st) (hN:1 ≤ N) (Jl:M ≤ 256) (JM:N ≤ 256)
    (F:ℕ → ℕ → ℕ) (hF:∀ i < M,∀ c < 2*N - 1,F i c < 2^st) :
    let P:=Nat.sub (Nat.mul 2 N) 1
    let YV:=Nat.mul (Nat.mul M P) st
    KL st (Nat.sub (Nat.shiftLeft 1 ZJ) 1) M N
      (FT (Nat.mul P st) M YV (Nat.sub (Nat.shiftLeft 1 YV) 1))
      (JW st M N F) =
      (List.range (M*N)).map (fun idx =>F (idx/N) (idx % N) % 2^ZJ):=by
  dsimp only
  set P:=2*N - 1
  have Ej:0 < P:=by omega
  have zbR:0 < P*st:=Nat.mul_pos Ej hst
  have htot_eq:M*(P*st) = Nat.mul (Nat.mul M (Nat.sub (Nat.mul 2 N) 1)) st:=by
    change M*(P*st) = M*P*st; ring
  obtain ⟨k,hMk,hms⟩:=zre 7 (P*st) M (Nat.mul (Nat.mul M (Nat.sub (Nat.mul 2 N) 1)) st) Jl (le_of_eq htot_eq)
  have hms_eq:FT (Nat.mul (Nat.sub (Nat.mul 2 N) 1) st) M
      (Nat.mul (Nat.mul M (Nat.sub (Nat.mul 2 N) 1)) st)
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul M (Nat.sub (Nat.mul 2 N) 1)) st)) 1) =
      Ff 7 (2^7) (P*st) M (Nat.mul (Nat.mul M (Nat.sub (Nat.mul 2 N) 1)) st)
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul M (Nat.sub (Nat.mul 2 N) 1)) st)) 1):=rfl
  rw [hms_eq]
  set ms:=Ff 7 (2^7) (P*st) M (Nat.mul (Nat.mul M (Nat.sub (Nat.mul 2 N) 1)) st)
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul M (Nat.sub (Nat.mul 2 N) 1)) st)) 1)
  unfold KL JW
  by_cases hN1:N = 1
  · subst hN1
    simp only [Nat.beq_refl,↓reduceIte,Nat.mul_one,Nat.div_one,Nat.mod_one]
    have zpy:P*st = st:=by dsimp [P]; omega
    rw [zpy] at hms
    have hw_eq:word (2^((2*1 - 1)*st)) M (fun i =>word (2^st) (2*1 - 1) (fun j =>F i j)) =
        word (2^st) M (fun i =>F i 0):=by
      rw [show (2*1 - 1)*st = st by omega]
      refine zT fun i _ =>?_
      simp only [word,show 2*1 - 1 = 1 by rfl,Finset.sum_range_one,pow_zero,Nat.mul_one]
    rw [hw_eq]
    exact zlj k ms st ZJ M (fun i =>F i 0) hst hlb hMk hms (fun i hi =>hF i hi 0 (by decide))
  · have hbn1:Nat.beq N 1 = false:=Bool.eq_false_iff.mpr (fun h =>hN1 (Nat.eq_of_beq_eq_true h))
    rw [hbn1,if_neg Bool.false_ne_true]
    have hblk_ltP:∀ i < M,word (2^st) P (F i) < 2^(P*st):=fun i hi =>by
      rw [Nat.mul_comm P st,pow_mul]
      exact QD (2^st) P _ (Nat.two_pow_pos st) (hF i hi)
    have hblk_mod:∀ i < M,word (2^st) P (F i) % 2^(N*st) = word (2^st) N (F i):=fun i hi =>by
      have hsp:word (2^st) P (F i) =
          word (2^st) N (F i)+(2^st)^N*word (2^st) (N - 1) (fun j =>F i (N+j)):=by
        rw [show P = N+(N - 1) by omega,Words.split]
      have hlo_lt:word (2^st) N (F i) < (2^st)^N :=
        QD (2^st) N _ (Nat.two_pow_pos st) (fun j hj =>hF i hi j (by omega))
      rw [Nat.mul_comm N st,pow_mul,hsp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlo_lt]
    dsimp only
    change ((Fs (P*st) (Nat.sub (Nat.shiftLeft 1 (N*st)) 1) ms M
        (word (2^(P*st)) M (fun i =>word (2^st) P (F i)))).map
        (zeg st (Nat.sub (Nat.shiftLeft 1 ZJ) 1) N)).flatten = _
    rw [zlj k ms (P*st) (N*st) M _ zbR (Nat.mul_le_mul_right st (by omega)) hMk hms hblk_ltP]
    rw [List.map_map]
    have hmap:((List.range M).map (zeg st (Nat.sub (Nat.shiftLeft 1 ZJ) 1) N ∘
          fun i =>word (2^st) P (F i) % 2^(N*st))) =
        (List.range M).map (fun i =>(List.range N).map (fun j =>F i j % 2^ZJ)):=by
      apply List.map_congr_left; intro i hi
      have hilt:=List.mem_range.mp hi
      dsimp only [Function.comp_apply]
      rw [hblk_mod i hilt,zwu st ZJ N (F i) hst hlb JM (fun j hj =>hF i hilt j (by omega))]
    rw [hmap]
    have hlen_fl:∀ k (G:ℕ → ℕ → ℕ),(((List.range k).map (fun i =>(List.range N).map (fun j =>G i j))).flatten).length = k*N:=by
      intro k G
      rw [List.length_flatten,List.map_map]
      have hcomp:List.length ∘ (fun i =>(List.range N).map (fun j =>G i j)) = fun _ =>N:=by funext i; simp
      rw [hcomp,zul]
    have hfl:∀ k (G:ℕ → ℕ → ℕ) t,t < k*N →
        (((List.range k).map (fun i =>(List.range N).map (fun j =>G i j))).flatten).getD t 0 =
          G (t/N) (t % N):=by
      intro k
      induction k with
      | zero =>intro _ _ ht; simp at ht
      | succ k ih =>
        intro G t ht
        rw [List.range_succ,List.map_append,List.map_singleton,List.flatten_append,List.flatten_singleton]
        by_cases htk:t < k*N
        · simp only [List.getD,List.getElem?_append_left (by rw [hlen_fl k G]; exact htk)]
          exact ih G t htk
        · rw [List.getD,List.getElem?_append_right (by rw [hlen_fl k G]; omega),hlen_fl k G,
            List.getElem?_map,List.getElem?_range (by rw [Nat.succ_mul] at ht; omega),Option.map_some,Option.getD_some]
          have YW:t/N = k:=by
            have h1:k ≤ t/N:=(Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            have h2:t/N < k+1:=(Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.succ_mul] using ht)
            omega
          have Ye:t % N = t - k*N:=by
            have:=Nat.div_add_mod t N; rw [YW,Nat.mul_comm] at this; omega
          rw [YW,Ye]
    apply List.ext_getElem
    · rw [hlen_fl,List.length_map,List.length_range]
    · intro idx h1 h2
      have zE:idx < M*N:=by simpa using h2
      rw [List.getElem_map,List.getElem_range]
      have hg:=hfl M (fun i j =>F i j % 2^ZJ) idx zE
      simpa only [List.getD,List.getElem?_eq_getElem h1,Option.getD_some] using hg
noncomputable def UN {st ZJ M N:ℕ}
    (hst:0 < st) (hlb:ZJ ≤ st) (hN:1 ≤ N) (Jl:M < 256) (JM:N < 256)
    (U V:ℕ → ℕ → ℕ)
    (hUV:∀ i < M,∀ c < 2*N - 1,U i c < 2^st ∧ V i c < 2^st)
    (ZM:∀ i < M,∀ j < N,U i j+(if j < N - 1 then V i (N+j) else 0) < 2^st) :
    let P:=Nat.sub (Nat.mul 2 N) 1
    let YV:=Nat.mul (Nat.mul M P) st
    KL st (Nat.sub (Nat.shiftLeft 1 ZJ) 1) M N
      (FT (Nat.mul P st) M YV (Nat.sub (Nat.shiftLeft 1 YV) 1))
      (Pj N (Nat.mul N st) (Fu st M N) (JW st M N U) (JW st M N V)) =
      (List.range (M*N)).map (fun idx =>
        (U (idx/N) (idx % N)+(if idx % N < N - 1 then V (idx/N) (N+idx % N) else 0)) % 2^ZJ):=by
  dsimp only
  rw [znN hst hN Jl U V hUV]
  exact zws hst hlb hN (by omega) (by omega) _ (fun i hi c hc =>by
    by_cases hcN:c < N
    · exact ZM i hi c hcN
    · rw [if_neg (by omega),Nat.add_zero]; exact (hUV i hi c hc).1)
noncomputable def Fv (a b:ℕ) :
    (if !(Nat.ble b a) then -((if !(Nat.ble b a) then Nat.sub b a else Nat.sub a b:ℕ):ℤ)
     else ((if !(Nat.ble b a) then Nat.sub b a else Nat.sub a b:ℕ):ℤ)) = (a:ℤ) - (b:ℤ):=by
  by_cases h:b ≤ a
  · rw [Nat.ble_eq.mpr h]; simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,ZN,Int.ofNat_sub h]
  · have hf:Nat.ble b a = false:=Bool.eq_false_iff.mpr fun hb =>h (Nat.ble_eq.mp hb)
    rw [hf]; simp only [Bool.not_false,↓reduceIte,ZN,Int.ofNat_sub (by omega:a ≤ b)]; ring
noncomputable def zl4 (a b:ℕ) :
    (((if Nat.ble b a then Nat.sub a b else Nat.sub b a) *
      (if Nat.ble b a then Nat.sub a b else Nat.sub b a):ℕ):ℤ) = ((a:ℤ) - (b:ℤ))*((a:ℤ) - (b:ℤ)):=by
  by_cases h:b ≤ a
  · rw [Nat.ble_eq.mpr h]; simp only [↓reduceIte,ZN,Nat.cast_mul,Int.ofNat_sub h]
  · have hf:Nat.ble b a = false:=Bool.eq_false_iff.mpr fun hb =>h (Nat.ble_eq.mp hb)
    rw [hf]; simp only [Bool.false_eq_true,↓reduceIte,ZN,Nat.cast_mul,Int.ofNat_sub (by omega:a ≤ b)]; ring
noncomputable def EQ (m1 m2:ℕ) (s1 s2:Bool) :
    (if (s1 != s2) then -((m1*m2:ℕ):ℤ) else ((m1*m2:ℕ):ℤ)) =
      (if s1 then -(m1:ℤ) else (m1:ℤ))*(if s2 then -(m2:ℤ) else (m2:ℤ)):=by
  cases s1 <;> cases s2 <;> simp
noncomputable def E3 (P Q:ℕ) (s:Bool) (r1 r2:ℕ)
    (h1:(P:ℤ)+(if s then -(Q:ℤ) else (Q:ℤ)) = 2*(r1:ℤ))
    (h2:(P:ℤ) - (if s then -(Q:ℤ) else (Q:ℤ)) = 2*(r2:ℤ)) :
    (if s then Nat.sub P (Nat.shiftRight (Nat.add P Q) 1) else Nat.shiftRight (Nat.add P Q) 1) = r1 ∧
    (if s then Nat.shiftRight (Nat.add P Q) 1 else Nat.sub P (Nat.shiftRight (Nat.add P Q) 1)) = r2:=by
  rw [Qv,Zg,ZN,Nat.shiftRight_eq_div_pow,pow_one]
  cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at h1 h2 ⊢ <;> constructor <;> omega
noncomputable def zgw (P Q:ℕ) (s:Bool) (hPQ:Q ≤ P)
    (heven:∃ k:ℤ,(P:ℤ)+(Q:ℤ) = 2*k) :
    let uhi:=Nat.shiftRight (Nat.add P Q) 1
    let ulo:=Nat.sub P uhi
    2*((if s then ulo else uhi:ℕ):ℤ) = (P:ℤ)+(if s then -(Q:ℤ) else (Q:ℤ)) ∧
    2*((if s then uhi else ulo:ℕ):ℤ) = (P:ℤ) - (if s then -(Q:ℤ) else (Q:ℤ)):=by
  obtain ⟨k,hk⟩:=heven
  dsimp only
  rw [Qv,Zg,ZN,Nat.shiftRight_eq_div_pow,pow_one]
  cases s <;> simp only [Bool.false_eq_true,↓reduceIte] <;> constructor <;> omega
noncomputable def zgx (P Q:ℕ) (sP sQ:Bool)
    (heven:∃ k:ℤ,(P:ℤ)+(Q:ℤ) = 2*k) :
    let vhi:=Nat.shiftRight (Nat.add P Q) 1
    let plt:=!(Nat.ble Q P)
    let vlo:=if plt then Nat.sub Q vhi else Nat.sub P vhi
    let sdiff:=sP != sQ
    let slo:=sP != plt
    let yp:=if sdiff then vlo else vhi
    let ym:=if sdiff then vhi else vlo
    let syp:=if sdiff then slo else sP
    let sym:=if sdiff then sP else slo
    2*(if syp then -(yp:ℤ) else (yp:ℤ)) =
      (if sP then -(P:ℤ) else (P:ℤ))+(if sQ then -(Q:ℤ) else (Q:ℤ)) ∧
    2*(if sym then -(ym:ℤ) else (ym:ℤ)) =
      (if sP then -(P:ℤ) else (P:ℤ)) - (if sQ then -(Q:ℤ) else (Q:ℤ)):=by
  obtain ⟨k,hk⟩:=heven
  dsimp only
  rw [Qv,Zg,Nat.shiftRight_eq_div_pow,pow_one]
  by_cases hle:Q ≤ P
  · rw [Nat.ble_eq.mpr hle]
    cases sP <;> cases sQ <;> simp [ZN] <;> constructor <;> omega
  · have hf:Nat.ble Q P = false:=Bool.eq_false_iff.mpr fun hb =>hle (Nat.ble_eq.mp hb)
    rw [hf]
    cases sP <;> cases sQ <;> simp [ZN] <;> constructor <;> omega
noncomputable def zdR (A0 A1 B0 B1:ℕ) (isSq:Bool):ℕ × ℕ :=
  zb (Nat.add A0 A1) fun sA =>
  if isSq then
    zb (Nat.mul sA sA) fun P =>
    zb (if Nat.ble A1 A0 then Nat.sub A0 A1 else Nat.sub A1 A0) fun dA =>
    zb (Nat.mul dA dA) fun Q =>
    zb (Nat.shiftRight (Nat.add P Q) 1) fun s01 =>
    zb (Nat.sub P s01) fun cross =>
    (s01,cross)
  else
    zb (Nat.add B0 B1) fun sB =>
    zb (Nat.mul sA sB) fun P =>
    let negA:=!(Nat.ble A1 A0)
    let negB:=!(Nat.ble B1 B0)
    zb (if negA then Nat.sub A1 A0 else Nat.sub A0 A1) fun dA =>
    zb (if negB then Nat.sub B1 B0 else Nat.sub B0 B1) fun dB =>
    zb (Nat.mul dA dB) fun Q =>
    zb (Nat.shiftRight (Nat.add P Q) 1) fun hi =>
    zb (Nat.sub P hi) fun lo =>
    if negA != negB then (lo,hi) else (hi,lo)
noncomputable def zj8 (A0 A1 B0 B1:ℕ) (isSq:Bool) (hsq:isSq = true → B0 = A0 ∧ B1 = A1) :
    zdR A0 A1 B0 B1 isSq = (A0*B0+A1*B1,A0*B1+A1*B0):=by
  unfold zdR
  dsimp only
  simp only [bindN_eq]
  cases isSq
  · simp only [Bool.false_eq_true,↓reduceIte,Zg,Zh]
    have hA:=Fv A0 A1
    have hB:=Fv B0 B1
    have hQ:=EQ
      (if !(Nat.ble A1 A0) then Nat.sub A1 A0 else Nat.sub A0 A1)
      (if !(Nat.ble B1 B0) then Nat.sub B1 B0 else Nat.sub B0 B1)
      (!(Nat.ble A1 A0)) (!(Nat.ble B1 B0))
    rw [hA,hB] at hQ
    have ⟨h1,h2⟩:=E3 ((A0+A1)*(B0+B1))
      ((if !(Nat.ble A1 A0) then Nat.sub A1 A0 else Nat.sub A0 A1) *
       (if !(Nat.ble B1 B0) then Nat.sub B1 B0 else Nat.sub B0 B1))
      ((!(Nat.ble A1 A0)) != (!(Nat.ble B1 B0)))
      (A0*B0+A1*B1) (A0*B1+A1*B0)
      (by rw [hQ]; push_cast; ring) (by rw [hQ]; push_cast; ring)
    by_cases hs:((!(Nat.ble A1 A0)) != (!(Nat.ble B1 B0))) = true
    · rw [if_pos hs]; simp only [hs,↓reduceIte] at h1 h2; exact Prod.ext h1 h2
    · rw [if_neg hs]; simp only [hs,↓reduceIte] at h1 h2; exact Prod.ext h1 h2
  · obtain ⟨hB0,hB1⟩:=hsq rfl
    rw [hB0,hB1]
    simp only [↓reduceIte,Zg,Zh]
    have hQ:=zl4 A0 A1
    have ⟨h1,h2⟩:=E3 ((A0+A1)*(A0+A1))
      ((if Nat.ble A1 A0 then Nat.sub A0 A1 else Nat.sub A1 A0) *
       (if Nat.ble A1 A0 then Nat.sub A0 A1 else Nat.sub A1 A0))
      false (A0*A0+A1*A1) (A0*A1+A1*A0)
      (by simp only [Bool.false_eq_true,↓reduceIte]; rw [hQ]; push_cast; ring)
      (by simp only [Bool.false_eq_true,↓reduceIte]; rw [hQ]; push_cast; ring)
    simp only [Bool.false_eq_true,↓reduceIte] at h1 h2
    exact Prod.ext h1 h2
noncomputable def zdS (A00 A01 A10 A11 B00 B01 B10 B11:ℕ) (isSq:Bool):ℕ × ℕ × ℕ × ℕ :=
  zb (Nat.add A00 A01) fun a0p =>
  zb (Nat.add A10 A11) fun a1p =>
  zb (Nat.add a0p a1p) fun QV =>
  let negA10:=!(Nat.ble a1p a0p)
  zb (if negA10 then Nat.sub a1p a0p else Nat.sub a0p a1p) fun UZ =>
  zb (Nat.add A00 A10) fun as0 =>
  zb (Nat.add A01 A11) fun as1 =>
  let negA01:=!(Nat.ble as1 as0)
  zb (if negA01 then Nat.sub as1 as0 else Nat.sub as0 as1) fun UY =>
  zb (Nat.add A00 A11) fun ad0 =>
  zb (Nat.add A01 A10) fun ad1 =>
  let negA11:=!(Nat.ble ad1 ad0)
  zb (if negA11 then Nat.sub ad1 ad0 else Nat.sub ad0 ad1) fun U2 =>
  if isSq then
    zb (Nat.mul QV QV) fun P00 =>
    zb (Nat.mul UY UY) fun P01 =>
    zb (Nat.mul UZ UZ) fun P10 =>
    zb (Nat.mul U2 U2) fun P11 =>
    zb (Nat.shiftRight (Nat.add P00 P01) 1) fun xp =>
    zb (Nat.sub P00 xp) fun xm =>
    zb (Nat.shiftRight (Nat.add P10 P11) 1) fun yp =>
    zb (Nat.shiftRight (Nat.add xp yp) 1) fun r00 =>
    zb (Nat.sub xp r00) fun r10 =>
    let p10lt:=!(Nat.ble P11 P10)
    zb (if p10lt then Nat.sub P11 yp else Nat.sub P10 yp) fun ym =>
    zb (Nat.shiftRight (Nat.add xm ym) 1) fun rhi =>
    zb (Nat.sub xm rhi) fun rlo =>
    if p10lt then (r00,rlo,r10,rhi) else (r00,rhi,r10,rlo)
  else
    zb (Nat.add B00 B01) fun b0p =>
    zb (Nat.add B10 B11) fun b1p =>
    zb (Nat.add b0p b1p) fun Ki =>
    let negB10:=!(Nat.ble b1p b0p)
    zb (if negB10 then Nat.sub b1p b0p else Nat.sub b0p b1p) fun Ed =>
    zb (Nat.add B00 B10) fun bs0 =>
    zb (Nat.add B01 B11) fun bs1 =>
    let negB01:=!(Nat.ble bs1 bs0)
    zb (if negB01 then Nat.sub bs1 bs0 else Nat.sub bs0 bs1) fun Ec =>
    zb (Nat.add B00 B11) fun bd0 =>
    zb (Nat.add B01 B10) fun bd1 =>
    let negB11:=!(Nat.ble bd1 bd0)
    zb (if negB11 then Nat.sub bd1 bd0 else Nat.sub bd0 bd1) fun Ee =>
    zb (Nat.mul QV Ki) fun P00 =>
    zb (Nat.mul UY Ec) fun P01 =>
    zb (Nat.mul UZ Ed) fun P10 =>
    zb (Nat.mul U2 Ee) fun P11 =>
    let s01:=negA01 != negB01
    let s10:=negA10 != negB10
    let s11:=negA11 != negB11
    zb (Nat.shiftRight (Nat.add P00 P01) 1) fun uhi =>
    zb (Nat.sub P00 uhi) fun ulo =>
    zb (Nat.shiftRight (Nat.add P10 P11) 1) fun vhi =>
    let p10lt:=!(Nat.ble P11 P10)
    zb (if p10lt then Nat.sub P11 vhi else Nat.sub P10 vhi) fun vlo =>
    let sdiff:=s10 != s11
    let slo:=s10 != p10lt
    let xp:=if s01 then ulo else uhi
    let xm:=if s01 then uhi else ulo
    let yp:=if sdiff then vlo else vhi
    let ym:=if sdiff then vhi else vlo
    let syp:=if sdiff then slo else s10
    let sym:=if sdiff then s10 else slo
    zb (Nat.shiftRight (Nat.add xp yp) 1) fun rphi =>
    zb (Nat.sub xp rphi) fun rplo =>
    zb (Nat.shiftRight (Nat.add xm ym) 1) fun rmhi =>
    zb (Nat.sub xm rmhi) fun rmlo =>
    (if syp then rplo else rphi,
     if sym then rmlo else rmhi,
     if syp then rphi else rplo,
     if sym then rmhi else rmlo)
noncomputable def zj9 (A00 A01 A10 A11 B00 B01 B10 B11:ℕ) (isSq:Bool)
    (hsq:isSq = true → B00 = A00 ∧ B01 = A01 ∧ B10 = A10 ∧ B11 = A11) :
    zdS A00 A01 A10 A11 B00 B01 B10 B11 isSq =
      (A00*B00+A01*B01+A10*B10+A11*B11,
       A00*B01+A01*B00+A10*B11+A11*B10,
       A00*B10+A01*B11+A10*B00+A11*B01,
       A00*B11+A01*B10+A10*B01+A11*B00):=by
  unfold zdS
  dsimp only
  simp only [bindN_eq]
  have UZ:=Fv (Nat.add A00 A01) (Nat.add A10 A11)
  have UY:=Fv (Nat.add A00 A10) (Nat.add A01 A11)
  have U2:=Fv (Nat.add A00 A11) (Nat.add A01 A10)
  have Ed:=Fv (Nat.add B00 B01) (Nat.add B10 B11)
  have Ec:=Fv (Nat.add B00 B10) (Nat.add B01 B11)
  have Ee:=Fv (Nat.add B00 B11) (Nat.add B01 B10)
  have zeZ:(if !(Nat.ble (Nat.add A01 A11) (Nat.add A00 A10))
      then Nat.sub (Nat.add A01 A11) (Nat.add A00 A10)
      else Nat.sub (Nat.add A00 A10) (Nat.add A01 A11)) ≤
      Nat.add (Nat.add A00 A01) (Nat.add A10 A11):=by
    simp only [Zg,ZN]; split_ifs <;> omega
  have zoZ:(if !(Nat.ble (Nat.add B01 B11) (Nat.add B00 B10))
      then Nat.sub (Nat.add B01 B11) (Nat.add B00 B10)
      else Nat.sub (Nat.add B00 B10) (Nat.add B01 B11)) ≤
      Nat.add (Nat.add B00 B01) (Nat.add B10 B11):=by
    simp only [Zg,ZN]; split_ifs <;> omega
  cases isSq
  · simp only [Bool.false_eq_true,↓reduceIte,Zh]
    set QV:=Nat.add (Nat.add A00 A01) (Nat.add A10 A11)
    set nA10:=!(Nat.ble (Nat.add A10 A11) (Nat.add A00 A01))
    set Jf:=if nA10 then Nat.sub (Nat.add A10 A11) (Nat.add A00 A01) else Nat.sub (Nat.add A00 A01) (Nat.add A10 A11)
    set nA01:=!(Nat.ble (Nat.add A01 A11) (Nat.add A00 A10))
    set JC:=if nA01 then Nat.sub (Nat.add A01 A11) (Nat.add A00 A10) else Nat.sub (Nat.add A00 A10) (Nat.add A01 A11)
    set nA11:=!(Nat.ble (Nat.add A01 A10) (Nat.add A00 A11))
    set Jg:=if nA11 then Nat.sub (Nat.add A01 A10) (Nat.add A00 A11) else Nat.sub (Nat.add A00 A11) (Nat.add A01 A10)
    set Ki:=Nat.add (Nat.add B00 B01) (Nat.add B10 B11)
    set nB10:=!(Nat.ble (Nat.add B10 B11) (Nat.add B00 B01))
    set I5:=if nB10 then Nat.sub (Nat.add B10 B11) (Nat.add B00 B01) else Nat.sub (Nat.add B00 B01) (Nat.add B10 B11)
    set nB01:=!(Nat.ble (Nat.add B01 B11) (Nat.add B00 B10))
    set FJ:=if nB01 then Nat.sub (Nat.add B01 B11) (Nat.add B00 B10) else Nat.sub (Nat.add B00 B10) (Nat.add B01 B11)
    set nB11:=!(Nat.ble (Nat.add B01 B10) (Nat.add B00 B11))
    set I6:=if nB11 then Nat.sub (Nat.add B01 B10) (Nat.add B00 B11) else Nat.sub (Nat.add B00 B11) (Nat.add B01 B10)
    have U4:=EQ JC FJ nA01 nB01
    have U5:=EQ Jf I5 nA10 nB10
    have U6:=EQ Jg I6 nA11 nB11
    rw [UY,Ec] at U4; rw [UZ,Ed] at U5; rw [U2,Ee] at U6
    have zfe:JC*FJ ≤ QV*Ki:=Nat.mul_le_mul zeZ zoZ
    have hev01:∃ k:ℤ,((QV*Ki:ℕ):ℤ)+((JC*FJ:ℕ):ℤ) = 2*k:=by
      have hpar:∃ t:ℤ,((QV*Ki:ℕ):ℤ)+(if (nA01 != nB01) then -((JC*FJ:ℕ):ℤ) else ((JC*FJ:ℕ):ℤ)) = 2*t :=
        ⟨((A00+A10:ℕ):ℤ)*((B00+B10:ℕ):ℤ)+((A01+A11:ℕ):ℤ)*((B01+B11:ℕ):ℤ),
          by rw [U4]; simp only [QV,Ki,Zg]; push_cast; ring⟩
      obtain ⟨t,ht⟩:=hpar
      cases hs:(nA01 != nB01)
      · exact ⟨t,by simpa [hs] using ht⟩
      · exact ⟨t+(JC*FJ:ℕ),by simp only [hs,↓reduceIte] at ht; linarith⟩
    have hev10:∃ k:ℤ,((Jf*I5:ℕ):ℤ)+((Jg*I6:ℕ):ℤ) = 2*k:=by
      have hpar:∃ t:ℤ,(if (nA10 != nB10) then -((Jf*I5:ℕ):ℤ) else ((Jf*I5:ℕ):ℤ)) +
          (if (nA11 != nB11) then -((Jg*I6:ℕ):ℤ) else ((Jg*I6:ℕ):ℤ)) = 2*t :=
        ⟨((A00:ℤ) - A10)*((B00:ℤ) - B10)+((A01:ℤ) - A11)*((B01:ℤ) - B11),
          by rw [U5,U6]; simp only [Zg]; push_cast; ring⟩
      obtain ⟨t,ht⟩:=hpar
      cases h1:(nA10 != nB10) <;> cases h2:(nA11 != nB11) <;> simp only [h1,h2,Bool.false_eq_true,↓reduceIte] at ht
      · exact ⟨t,ht⟩
      · exact ⟨t+(Jg*I6:ℕ),by linarith⟩
      · exact ⟨t+(Jf*I5:ℕ),by linarith⟩
      · exact ⟨-t,by linarith⟩
    obtain ⟨hxp,hxm⟩:=zgw (QV*Ki) (JC*FJ) (nA01 != nB01) zfe hev01
    obtain ⟨hyp,hym⟩:=zgx (Jf*I5) (Jg*I6) (nA10 != nB10) (nA11 != nB11) hev10
    set uhi:=Nat.shiftRight (Nat.add (QV*Ki) (JC*FJ)) 1
    set ulo:=Nat.sub (QV*Ki) uhi
    set vhi:=Nat.shiftRight (Nat.add (Jf*I5) (Jg*I6)) 1
    set p10lt:=!(Nat.ble (Jg*I6) (Jf*I5))
    set vlo:=if p10lt then Nat.sub (Jg*I6) vhi else Nat.sub (Jf*I5) vhi
    set sdiff:=(nA10 != nB10) != (nA11 != nB11)
    set slo:=(nA10 != nB10) != p10lt
    set xp:=if (nA01 != nB01) then ulo else uhi
    set xm:=if (nA01 != nB01) then uhi else ulo
    set yp:=if sdiff then vlo else vhi
    set ym:=if sdiff then vhi else vlo
    set syp:=if sdiff then slo else (nA10 != nB10)
    set sym:=if sdiff then (nA10 != nB10) else slo
    have ⟨hr00,hr10⟩:=E3 xp yp syp
      (A00*B00+A01*B01+A10*B10+A11*B11)
      (A00*B10+A01*B11+A10*B00+A11*B01)
      (by have:2*((xp:ℤ)+(if syp then -(yp:ℤ) else (yp:ℤ))) =
            4*((A00*B00+A01*B01+A10*B10+A11*B11:ℕ):ℤ):=by
            rw [mul_add,hxp,hyp,U4,U5,U6]; simp only [QV,Ki,Zg]; push_cast; ring
          linarith)
      (by have:2*((xp:ℤ) - (if syp then -(yp:ℤ) else (yp:ℤ))) =
            4*((A00*B10+A01*B11+A10*B00+A11*B01:ℕ):ℤ):=by
            rw [mul_sub,hxp,hyp,U4,U5,U6]; simp only [QV,Ki,Zg]; push_cast; ring
          linarith)
    have ⟨hr01,hr11⟩:=E3 xm ym sym
      (A00*B01+A01*B00+A10*B11+A11*B10)
      (A00*B11+A01*B10+A10*B01+A11*B00)
      (by have:2*((xm:ℤ)+(if sym then -(ym:ℤ) else (ym:ℤ))) =
            4*((A00*B01+A01*B00+A10*B11+A11*B10:ℕ):ℤ):=by
            rw [mul_add,hxm,hym,U4,U5,U6]; simp only [QV,Ki,Zg]; push_cast; ring
          linarith)
      (by have:2*((xm:ℤ) - (if sym then -(ym:ℤ) else (ym:ℤ))) =
            4*((A00*B11+A01*B10+A10*B01+A11*B00:ℕ):ℤ):=by
            rw [mul_sub,hxm,hym,U4,U5,U6]; simp only [QV,Ki,Zg]; push_cast; ring
          linarith)
    exact Prod.ext hr00 (Prod.ext hr01 (Prod.ext hr10 hr11))
  · obtain ⟨h00,h01,h10,h11⟩:=hsq rfl
    rw [h00,h01,h10,h11]
    simp only [↓reduceIte,Zh]
    set QV:=Nat.add (Nat.add A00 A01) (Nat.add A10 A11)
    set nA10:=!(Nat.ble (Nat.add A10 A11) (Nat.add A00 A01))
    set Jf:=if nA10 then Nat.sub (Nat.add A10 A11) (Nat.add A00 A01) else Nat.sub (Nat.add A00 A01) (Nat.add A10 A11)
    set nA01:=!(Nat.ble (Nat.add A01 A11) (Nat.add A00 A10))
    set JC:=if nA01 then Nat.sub (Nat.add A01 A11) (Nat.add A00 A10) else Nat.sub (Nat.add A00 A10) (Nat.add A01 A11)
    set nA11:=!(Nat.ble (Nat.add A01 A10) (Nat.add A00 A11))
    set Jg:=if nA11 then Nat.sub (Nat.add A01 A10) (Nat.add A00 A11) else Nat.sub (Nat.add A00 A11) (Nat.add A01 A10)
    have U4:((JC*JC:ℕ):ℤ) = ((Nat.add A00 A10:ℤ) - (Nat.add A01 A11:ℤ))*((Nat.add A00 A10:ℤ) - (Nat.add A01 A11:ℤ)):=by
      have h:=EQ JC JC nA01 nA01; rw [UY] at h; simpa using h
    have U5:((Jf*Jf:ℕ):ℤ) = ((Nat.add A00 A01:ℤ) - (Nat.add A10 A11:ℤ))*((Nat.add A00 A01:ℤ) - (Nat.add A10 A11:ℤ)):=by
      have h:=EQ Jf Jf nA10 nA10; rw [UZ] at h; simpa using h
    have U6:((Jg*Jg:ℕ):ℤ) = ((Nat.add A00 A11:ℤ) - (Nat.add A01 A10:ℤ))*((Nat.add A00 A11:ℤ) - (Nat.add A01 A10:ℤ)):=by
      have h:=EQ Jg Jg nA11 nA11; rw [U2] at h; simpa using h
    have zfe:JC*JC ≤ QV*QV:=Nat.mul_le_mul zeZ zeZ
    have hev01:∃ k:ℤ,((QV*QV:ℕ):ℤ)+((JC*JC:ℕ):ℤ) = 2*k :=
      ⟨((A00+A10:ℕ):ℤ)^2+((A01+A11:ℕ):ℤ)^2,
        by rw [U4]; simp only [QV,Zg]; push_cast; ring⟩
    have hev10:∃ k:ℤ,((Jf*Jf:ℕ):ℤ)+((Jg*Jg:ℕ):ℤ) = 2*k :=
      ⟨((A00:ℤ) - A10)^2+((A01:ℤ) - A11)^2,
        by rw [U5,U6]; simp only [Zg]; push_cast; ring⟩
    obtain ⟨hxp,hxm⟩:=zgw (QV*QV) (JC*JC) false zfe hev01
    obtain ⟨hyp,hym⟩:=zgx (Jf*Jf) (Jg*Jg) false false hev10
    simp only [Bool.false_eq_true,↓reduceIte,bne_self_eq_false,Bool.false_bne] at hxp hxm hyp hym
    set xp:=Nat.shiftRight (Nat.add (QV*QV) (JC*JC)) 1
    set xm:=Nat.sub (QV*QV) xp
    set yp:=Nat.shiftRight (Nat.add (Jf*Jf) (Jg*Jg)) 1
    set p10lt:=!(Nat.ble (Jg*Jg) (Jf*Jf))
    set ym:=if p10lt then Nat.sub (Jg*Jg) yp else Nat.sub (Jf*Jf) yp
    have ⟨hr00,hr10⟩:=E3 xp yp false
      (A00*A00+A01*A01+A10*A10+A11*A11)
      (A00*A10+A01*A11+A10*A00+A11*A01)
      (by simp only [Bool.false_eq_true,↓reduceIte]
          have:2*((xp:ℤ)+(yp:ℤ)) =
            4*((A00*A00+A01*A01+A10*A10+A11*A11:ℕ):ℤ):=by
            rw [mul_add,hxp,hyp,U4,U5,U6]; simp only [QV,Zg]; push_cast; ring
          linarith)
      (by simp only [Bool.false_eq_true,↓reduceIte]
          have:2*((xp:ℤ) - (yp:ℤ)) =
            4*((A00*A10+A01*A11+A10*A00+A11*A01:ℕ):ℤ):=by
            rw [mul_sub,hxp,hyp,U4,U5,U6]; simp only [QV,Zg]; push_cast; ring
          linarith)
    simp only [Bool.false_eq_true,↓reduceIte] at hr00 hr10
    have ⟨hr01,hr11⟩:=E3 xm ym p10lt
      (A00*A01+A01*A00+A10*A11+A11*A10)
      (A00*A11+A01*A10+A10*A01+A11*A00)
      (by have:2*((xm:ℤ)+(if p10lt then -(ym:ℤ) else (ym:ℤ))) =
            4*((A00*A01+A01*A00+A10*A11+A11*A10:ℕ):ℤ):=by
            rw [mul_add,hxm,hym,U4,U5,U6]; simp only [QV,Zg]; push_cast; ring
          linarith)
      (by have:2*((xm:ℤ) - (if p10lt then -(ym:ℤ) else (ym:ℤ))) =
            4*((A00*A11+A01*A10+A10*A01+A11*A00:ℕ):ℤ):=by
            rw [mul_sub,hxm,hym,U4,U5,U6]; simp only [QV,Zg]; push_cast; ring
          linarith)
    by_cases hp:p10lt = true
    · rw [if_pos hp]; simp only [hp,↓reduceIte] at hr01 hr11; exact Prod.ext hr00 (Prod.ext hr01 (Prod.ext hr10 hr11))
    · rw [if_neg hp]; simp only [hp,↓reduceIte] at hr01 hr11; exact Prod.ext hr00 (Prod.ext hr01 (Prod.ext hr10 hr11))
noncomputable def Yp (W M N S Lc:ℕ) (isSq:Bool) (xs ys:List ℕ):List ℕ :=
  let st:=Nat.mul S W
  let P:=Nat.sub (Nat.mul 2 N) 1
  let YV:=Nat.mul (Nat.mul M P) st
  let ZJ:=Nat.mul Lc W
  zb (Nat.sub (Nat.shiftLeft 1 YV) 1) fun Vm =>
  zb (Fu st M N) fun J3 =>
  zb (Yi st M N xs) fun A =>
  zb (if isSq then Nat.mul A A else Nat.mul A (Yi st M N ys)) fun prod =>
  zb (Iv st M N Vm J3 prod) fun folded =>
  zb (Nat.shiftRight Vm (Nat.sub YV ZJ)) fun QF =>
  zF (FT (Nat.mul P st) M YV Vm) fun ms =>
  KL st QF M N ms folded
noncomputable def Vz (W M N S Lc:ℕ) (isSq:Bool) (xs ys:List ℕ):List ℕ :=
  let st:=Nat.mul S W
  let P:=Nat.sub (Nat.mul 2 N) 1
  let YV:=Nat.mul (Nat.mul M P) st
  let nSt:=Nat.mul N st
  let ZJ:=Nat.mul Lc W
  let blk:=Nat.mul M N
  zb (Nat.sub (Nat.shiftLeft 1 YV) 1) fun Vm =>
  zb (Fu st M N) fun J3 =>
  zb (Yi st M N (xs.take blk)) fun A0 =>
  zb (Yi st M N (xs.drop blk)) fun A1 =>
  zb (if isSq then A0 else Yi st M N (ys.take blk)) fun B0 =>
  zb (if isSq then A1 else Yi st M N (ys.drop blk)) fun B1 =>
  Yq (zdR A0 A1 B0 B1 isSq) fun s01 cr =>
  zb (Nat.add (Nat.land s01 Vm) (Nat.shiftRight cr YV)) fun u0 =>
  zb (Nat.add (Nat.shiftRight s01 YV) (Nat.land cr Vm)) fun u1 =>
  zb (Pj N nSt J3 u0 u0) fun r0 =>
  zb (Pj N nSt J3 u1 u1) fun r1 =>
  zb (Nat.shiftRight Vm (Nat.sub YV ZJ)) fun QF =>
  zF (FT (Nat.mul P st) M YV Vm) fun ms =>
  KL st QF M N ms r0 ++ KL st QF M N ms r1
noncomputable def ZZ (W M N S Lc:ℕ) (isSq:Bool) (xs ys:List ℕ):List ℕ :=
  let st:=Nat.mul S W
  let P:=Nat.sub (Nat.mul 2 N) 1
  let YV:=Nat.mul (Nat.mul M P) st
  let ZJ:=Nat.mul Lc W
  let blk:=Nat.mul M N
  zb (Nat.sub (Nat.shiftLeft 1 YV) 1) fun Vm =>
  zb (Fu st M N) fun J3 =>
  zb (Yi st M N (xs.take blk)) fun A0 =>
  zb (Yi st M N (xs.drop blk)) fun A1 =>
  zb (if isSq then A0 else Yi st M N (ys.take blk)) fun B0 =>
  zb (if isSq then A1 else Yi st M N (ys.drop blk)) fun B1 =>
  Yq (zdR A0 A1 B0 B1 isSq) fun s01 cr =>
  zb (Iv st M N Vm J3 s01) fun r0 =>
  zb (Iv st M N Vm J3 cr) fun r1 =>
  zb (Nat.shiftRight Vm (Nat.sub YV ZJ)) fun QF =>
  zF (FT (Nat.mul P st) M YV Vm) fun ms =>
  KL st QF M N ms r0 ++ KL st QF M N ms r1
noncomputable def VY (W M N S Lc:ℕ) (isSq:Bool) (xs ys:List ℕ):List ℕ :=
  let st:=Nat.mul S W
  let P:=Nat.sub (Nat.mul 2 N) 1
  let YV:=Nat.mul (Nat.mul M P) st
  let ZJ:=Nat.mul Lc W
  let blk:=Nat.mul M N
  zb (Nat.sub (Nat.shiftLeft 1 YV) 1) fun Vm =>
  zb (Fu st M N) fun J3 =>
  zb (Yi st M N (xs.take blk)) fun A00 =>
  zb (Yi st M N ((xs.drop blk).take blk)) fun A01 =>
  zb (Yi st M N ((xs.drop (Nat.mul 2 blk)).take blk)) fun A10 =>
  zb (Yi st M N (xs.drop (Nat.mul 3 blk))) fun A11 =>
  zb (if isSq then A00 else Yi st M N (ys.take blk)) fun B00 =>
  zb (if isSq then A01 else Yi st M N ((ys.drop blk).take blk)) fun B01 =>
  zb (if isSq then A10 else Yi st M N ((ys.drop (Nat.mul 2 blk)).take blk)) fun B10 =>
  zb (if isSq then A11 else Yi st M N (ys.drop (Nat.mul 3 blk))) fun B11 =>
  Io (zdS A00 A01 A10 A11 B00 B01 B10 B11 isSq) fun r00 r01 r10 r11 =>
  zb (Iv st M N Vm J3 r00) fun f00 =>
  zb (Iv st M N Vm J3 r01) fun f01 =>
  zb (Iv st M N Vm J3 r10) fun f10 =>
  zb (Iv st M N Vm J3 r11) fun f11 =>
  zb (Nat.shiftRight Vm (Nat.sub YV ZJ)) fun QF =>
  zF (FT (Nat.mul P st) M YV Vm) fun ms =>
  KL st QF M N ms f00 ++ KL st QF M N ms f01 ++
  KL st QF M N ms f10 ++ KL st QF M N ms f11
noncomputable def Fq (W M N S Lc:ℕ) (isSq:Bool) (xs ys:List ℕ):List ℕ :=
  let st:=Nat.mul S W
  let P:=Nat.sub (Nat.mul 2 N) 1
  let YV:=Nat.mul (Nat.mul M P) st
  let nSt:=Nat.mul N st
  let ZJ:=Nat.mul Lc W
  let blk:=Nat.mul M N
  zb (Nat.sub (Nat.shiftLeft 1 YV) 1) fun Vm =>
  zb (Fu st M N) fun J3 =>
  zb (Yi st M N (xs.take blk)) fun A00 =>
  zb (Yi st M N ((xs.drop blk).take blk)) fun A01 =>
  zb (Yi st M N ((xs.drop (Nat.mul 2 blk)).take blk)) fun A10 =>
  zb (Yi st M N (xs.drop (Nat.mul 3 blk))) fun A11 =>
  zb (if isSq then A00 else Yi st M N (ys.take blk)) fun B00 =>
  zb (if isSq then A01 else Yi st M N ((ys.drop blk).take blk)) fun B01 =>
  zb (if isSq then A10 else Yi st M N ((ys.drop (Nat.mul 2 blk)).take blk)) fun B10 =>
  zb (if isSq then A11 else Yi st M N (ys.drop (Nat.mul 3 blk))) fun B11 =>
  Io (zdS A00 A01 A10 A11 B00 B01 B10 B11 isSq) fun sX0 sX1 cX0 cX1 =>
  zb (Nat.add (Nat.land sX0 Vm) (Nat.shiftRight cX0 YV)) fun x0y0 =>
  zb (Nat.add (Nat.shiftRight sX0 YV) (Nat.land cX0 Vm)) fun x1y0 =>
  zb (Nat.add (Nat.land sX1 Vm) (Nat.shiftRight cX1 YV)) fun x0y1 =>
  zb (Nat.add (Nat.shiftRight sX1 YV) (Nat.land cX1 Vm)) fun x1y1 =>
  zb (Pj N nSt J3 x0y0 x0y1) fun f00 =>
  zb (Pj N nSt J3 x0y1 x0y0) fun f01 =>
  zb (Pj N nSt J3 x1y0 x1y1) fun f10 =>
  zb (Pj N nSt J3 x1y1 x1y0) fun f11 =>
  zb (Nat.shiftRight Vm (Nat.sub YV ZJ)) fun QF =>
  zF (FT (Nat.mul P st) M YV Vm) fun ms =>
  KL st QF M N ms f00 ++ KL st QF M N ms f01 ++
  KL st QF M N ms f10 ++ KL st QF M N ms f11
noncomputable def zi (q B:ℕ) {k:ℕ} (idx:zf B k → ℕ) (c i:ℕ):ℕ :=
  ∑ t:zf B k,if idx t = i ∧ YQ t % q = c % q then 1 else 0
noncomputable def It (q B:ℕ) (bin:ℕ → ℕ) (k c i:ℕ) :
    zi q B (index bin:zf B k → ℕ) c i = count q B bin k c i:=by
  rw [Pg]; rfl
noncomputable def zH (s c sl:ℕ) {k:ℕ} (idx:zf B k → ℕ):Prop :=
  ∀ t:zf B k,c*idx t ≤ index (zc s) t ∧ index (zc s) t ≤ c*idx t+sl
noncomputable def Zv (s k:ℕ):zH s 1 0 (index (zc s):zf B k → ℕ) :=
  fun t =>by simp
noncomputable def FO {k:ℕ} (idx:zf B k → ℕ) (t:zf B k):ℕ:=idx t/2
noncomputable def zJ {s c sl k:ℕ} {idx:zf B k → ℕ}
    (h:zH s c sl idx):zH s (2*c) (sl+c) (FO idx):=by
  intro t
  obtain ⟨h1,h2⟩:=h t
  dsimp only [FO]
  have hmul:2*(idx t/2) ≤ idx t ∧ idx t ≤ 2*(idx t/2)+1:=by omega
  constructor
  · calc 2*c*(idx t/2) = c*(2*(idx t/2)):=by ring
      _ ≤ c*idx t:=Nat.mul_le_mul_left c hmul.1
      _ ≤ index (zc s) t:=h1
  · calc index (zc s) t ≤ c*idx t+sl:=h2
      _ ≤ c*(2*(idx t/2)+1)+sl:=Nat.add_le_add_right (Nat.mul_le_mul_left c hmul.2) sl
      _ = 2*c*(idx t/2)+(sl+c):=by ring
noncomputable def Vl {ka kb:ℕ} (idxA:zf B ka → ℕ) (idxB:zf B kb → ℕ)
    (t:zf B (ka+kb)):ℕ :=
  idxA (fun a =>t (finSumFinEquiv (Sum.inl a))) +
  idxB (fun b =>t (finSumFinEquiv (Sum.inr b)))
noncomputable def zy {s c slA slB ka kb:ℕ}
    {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ}
    (hA:zH s c slA idxA) (hB:zH s c slB idxB) :
    zH s c (slA+slB) (Vl idxA idxB):=by
  intro t
  let t1:zf B ka:=fun a =>t (finSumFinEquiv (Sum.inl a))
  let t2:zf B kb:=fun b =>t (finSumFinEquiv (Sum.inr b))
  obtain ⟨hA1,hA2⟩:=hA t1
  obtain ⟨hB1,hB2⟩:=hB t2
  have zE:index (zc s) t = index (zc s) t1+index (zc s) t2:=by
    unfold index; rw [← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
  have Po:Vl idxA idxB t = idxA t1+idxB t2:=rfl
  rw [Po,zE,Nat.mul_add]; omega
noncomputable def zgD (q:ℕ) {k:ℕ} (idx:zf B k → ℕ) (c i:ℕ) :
    zi q B (FO idx) c i = zi q B idx c (2*i)+zi q B idx c (2*i+1):=by
  unfold zi FO
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ =>?_
  split_ifs <;> omega
noncomputable def zgE {q s c sl k:ℕ} {idx:zf B k → ℕ}
    (hb:zH s c sl idx) (a i:ℕ) :
    zi q B idx a i ≤ ∑ r ∈ range (sl+1),count 1 B (zc s) k 0 (c*i+r):=by
  classical
  simp_rw [zi,Pg,Nat.mod_one,and_true]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro t _
  by_cases h:idx t = i ∧ YQ t % q = a % q
  · rw [if_pos h]
    obtain ⟨h1,h2⟩:=hb t
    rw [h.1] at h1 h2
    have hr:index (zc s) t - c*i ∈ range (sl+1):=Finset.mem_range.mpr (by omega)
    have hge:(if index (zc s) t = c*i+(index (zc s) t - c*i) then 1 else 0) ≤
        ∑ r ∈ range (sl+1),if index (zc s) t = c*i+r then 1 else 0 :=
      Finset.single_le_sum (f:=fun r =>if index (zc s) t = c*i+r then 1 else 0) (fun _ _ =>Nat.zero_le _) hr
    rwa [Nat.add_sub_cancel' h1,if_pos rfl] at hge
  · rw [if_neg h]; exact Nat.zero_le _
noncomputable def zdc {q s c sl k M:ℕ} {idx:zf B k → ℕ}
    (hb:zH s c sl idx) {a i:ℕ}
    (hM:∀ r ≤ sl,count 1 B (zc s) k 0 (c*i+r) ≤ M)
    (hlt:(sl+1)*M < 2^zV s) :
    zi q B idx a i < 2^zV s:=by
  calc zi q B idx a i
      ≤ ∑ r ∈ range (sl+1),count 1 B (zc s) k 0 (c*i+r):=zgE hb a i
    _ ≤ ∑ _r ∈ range (sl+1),M:=Finset.sum_le_sum fun r hr =>hM r (by have:=Finset.mem_range.mp hr; omega)
    _ = (sl+1)*M:=by simp
    _ < 2^zV s:=hlt
noncomputable def zmD {q s c sl k L:ℕ} {idx:zf B k → ℕ}
    (hs1:1 ≤ s) (hs4:s ≤ 4) (hk1:1 ≤ k) (hk7:k ≤ 7)
    (hb:zH s c sl idx)
    (hL:∀ i < L,c*i+sl < zo s k)
    (Vs:(sl+1)*Y2 s k < 2^zV s) :
    ∀ a i,i < L → zi q B idx a i < 2^zV s:=fun _ i hi =>
  zdc hb (fun r hr =>FY hs1 hs4 hk1 hk7 (by have:=hL i hi; omega)) Vs
noncomputable def zmE {q s c sl L:ℕ} {idx:zf B 2 → ℕ}
    (hs1:1 ≤ s) (hs4:s ≤ 4) (hb:zH s c sl idx)
    (hL:∀ i < L,c*i+sl < zo s 4) (Vs:(sl+1)*32767 < 2^zV s) :
    ∀ a i,i < L → zi q B idx a i < 2^zV s:=fun _ i hi =>
  zdc hb (fun r hr =>ztf hs1 hs4 (by have:=hL i hi; omega)) Vs
noncomputable def zmF {q s c sl L:ℕ} {idx:zf B 3 → ℕ}
    (hs1:1 ≤ s) (hs4:s ≤ 4) (hb:zH s c sl idx)
    (hL:∀ i < L,c*i+sl < zo s 6) (Vs:(sl+1)*1023 < 2^zV s) :
    ∀ a i,i < L → zi q B idx a i < 2^zV s:=fun _ i hi =>
  zdc hb (fun r hr =>ztg hs1 hs4 (by have:=hL i hi; omega)) Vs
noncomputable def zmG {q s c sl L:ℕ} {idx:zf B 4 → ℕ}
    (hs1:1 ≤ s) (hs4:s ≤ 4) (hb:zH s c sl idx)
    (hL:∀ i < L,c*i+sl < zo s 5) (Vs:(sl+1)*524287 < 2^zV s) :
    ∀ a i,i < L → zi q B idx a i < 2^zV s:=fun _ i hi =>
  zdc hb (fun r hr =>zth hs1 hs4 (by have:=hL i hi; omega)) Vs
noncomputable def Ve {q s a i:ℕ} (hs:0 < s) (YW:s ∣ zw)
    (hi:zo s 1 ≤ i):zi q B (index (zc s):zf B 1 → ℕ) a i = 0:=by
  rw [It]; exact IU hs YW (by simpa [zo] using hi)
noncomputable def zS (q s:ℕ) {k:ℕ} (idx:zf B k → ℕ) (L:ℕ) (res:List ℕ) (xs:List ℕ):Prop :=
  xs.length = res.length ∧
  ∀ i < res.length,
    xs.getD i 0 = word (2^zV s) L (zi q B idx (res.getD i 0))
noncomputable def zcB:ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ =>[]
  | d+1,w,h =>Yj (d+1) h w :: zcB d (Nat.mul 2 w) (Nat.mul 2 h)
noncomputable def zcA:ℕ → ℕ → List ℕ → ℕ → ℕ
  | _,_,[],x =>x
  | w,h,m::ms,x =>
    zb x fun x =>
    zb (zcA (Nat.mul 2 w) (Nat.mul 2 h) ms x) fun r =>
    Nat.land (Nat.lor r (Nat.shiftLeft r (Nat.sub h w))) m
set_option maxHeartbeats 900000 in
noncomputable def zt7 (w h a b j:ℕ) (hw:0 < w) (hh:2*w ≤ h)
    (ha:a < 2^w) (hb:b < 2^w) :
    (((a+b*2^w).testBit j || ((a+b*2^w)*2^(h-w)).testBit j) &&
      ((2^w-1)+(2^w-1)*2^h).testBit j) = (a+b*2^h).testBit j:=by
  have hm:2^w-1 < 2^h:=lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) (by decide))
    (Nat.pow_le_pow_right (by decide) (by omega))
  have ah:a < 2^h:=ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← Nat.shiftLeft_eq (a+b*2^w) (h-w),Nat.testBit_shiftLeft,Nat.add_comm a,Nat.add_comm a,
    Nat.add_comm (2^w-1),BaseSieve.testBit_pair w b a j ha,BaseSieve.testBit_pair h b a j ah,BaseSieve.testBit_pair h _ _ j hm]
  by_cases hj:j < w
  · simp [hj,show j < h by omega,show ¬ h-w ≤ j by omega,Nat.testBit_two_pow_sub_one]
  by_cases hjh:j < h
  · simp [hj,hjh,Nat.testBit_two_pow_sub_one,Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (show w ≤ j by omega)))]
  have hbj:=Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (show w ≤ j-w by omega)))
  rw [BaseSieve.testBit_pair w b a (j-(h-w)) ha]
  simp only [if_neg hj,if_neg hjh,hbj,Bool.false_or,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show h-w ≤ j by omega),Bool.true_and,if_neg (show ¬j-(h-w) < w by omega),
    show j-(h-w)-w = j-h by omega]
  by_cases hjw:j-h < w
  · simp [hjw]
  · simp [hjw,Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (show w ≤ j-h by omega)))]
set_option maxHeartbeats 1500000 in
noncomputable def zt8 (d w h:ℕ) (hw:0 < w) (hh:2*w ≤ h) (f:ℕ → ℕ)
    (hf:∀ i < 2^d,f i < 2^w) :
    zcA w h (zcB d w h) (word (2^w) (2^d) f) = word (2^h) (2^d) f:=by
  induction d generalizing w h f with
  | zero =>simp [zcB,zcA,word]
  | succ d ih =>
    let a:=fun i =>f (2*i)
    let b:=fun i =>f (2*i+1)
    have ha:∀ i < 2^d,a i < 2^w:=fun i hi =>hf _ (by rw [pow_succ']; omega)
    have hb:∀ i < 2^d,b i < 2^w:=fun i hi =>hf _ (by rw [pow_succ']; omega)
    have fit:∀ i < 2^d,a i+b i*2^w < 2^(2*w):=by
      intro i hi; rw [two_mul,pow_add]; nlinarith [ha i hi,hb i hi]
    have hh':2^w ≤ (2:ℕ)^h:=Nat.pow_le_pow_right (by decide) (by omega)
    have fit':∀ i < 2^d,a i+b i*2^h < 2^(2*h):=by
      intro i hi; rw [two_mul,pow_add]; nlinarith [(ha i hi).trans_le hh',(hb i hi).trans_le hh']
    have fitm:(2^w-1)+(2^w-1)*2^h < 2^(2*h):=by
      rw [two_mul,pow_add]; have hmw:2^w-1 < 2^h:=lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) (by decide)) hh'; nlinarith
    have fits:∀ i < 2^d,(a i+b i*2^w)*2^(h-w) < 2^(2*h):=by
      intro i hi; exact (Nat.mul_lt_mul_of_pos_right (fit i hi) (Nat.two_pow_pos _)).trans_le
        (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    simp only [zcB,zcA,bindN_eq,Zh]
    rw [Kz,pow_succ',ShiftPack.word_pair_group,ShiftPack.word_pair_group,ShiftPack.word_pair_group]
    rw [ih (2*w) (2*h) (by omega) (by omega) _ fit]
    change ((word (2^(2*h)) (2^d) (fun i =>a i+b i*2^w) ||| (word (2^(2*h)) (2^d) (fun i =>a i+b i*2^w) <<< (h-w))) &&& _) = _
    rw [Nat.shiftLeft_eq,ZQ]
    have hp:0 < 2*h:=by omega
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and,Nat.testBit_or,QI hp _ (fun i hi =>(fit i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),QI hp _ fits,QI hp _ (fun _ _ =>fitm),QI hp _ fit']
    by_cases hj:j/(2*h) < 2^d
    · simp only [hj,decide_true,Bool.true_and]
      exact zt7 w h _ _ _ hw hh (ha _ hj) (hb _ hj)
    · simp [hj]
noncomputable def QY (q d W:ℕ) (res:List ℕ):List ℕ :=
  zd (zcB d 8 W) fun ms =>
  res.map (fun a =>zcA 8 W ms (JK q a))
noncomputable def zs (W L:ℕ) (xs:List ℕ):List ℕ :=
  zb (Nat.sub (Nat.shiftLeft 1 (Nat.mul L W)) 1) fun m =>
  xs.map (fun x =>Nat.land x m)
noncomputable def zG (d W:ℕ) (xs:List ℕ):List ℕ :=
  zd (Vn d (Nat.mul 2 W) (Nat.mul 2 W)) fun sh =>
  zb (Yj d (Nat.mul 2 W) W) fun ev =>
  xs.map (zbC W sh ev)
noncomputable def Qb (q:ℕ) (res:List ℕ):Bool :=
  let us:=JV q
  Nat.beq res.length us.length &&
  res.all (fun a =>Nat.blt a q && Nat.beq (Nat.gcd a q) 1) &&
  us.all (fun a =>res.elem a)
noncomputable def JA (q M N g1 g2:ℕ) (res:List ℕ):Bool :=
  Qb q res &&
  Nat.beq res.length (Nat.mul M N) &&
  Nat.beq (Nat.mod (g1^M) q) (Nat.mod 1 q) &&
  Nat.beq (Nat.mod (g2^N) q) (Nat.mod 1 q) &&
  (List.range M).all (fun i =>
    (List.range N).all (fun j =>
      Nat.beq (res.getD (Nat.add (Nat.mul i N) j) 0) (Nat.mod (Nat.mul (g1^i) (g2^j)) q)))
noncomputable def Ku (q M N h g1 g2:ℕ) (res:List ℕ):Bool :=
  Qb q res &&
  Nat.beq res.length (Nat.mul 2 (Nat.mul M N)) &&
  Nat.beq (Nat.mod (h^2) q) (Nat.mod 1 q) &&
  Nat.beq (Nat.mod (g1^M) q) (Nat.mod 1 q) &&
  Nat.beq (Nat.mod (g2^N) q) (Nat.mod 1 q) &&
  (List.range 2).all (fun b =>
    (List.range M).all (fun i =>
      (List.range N).all (fun j =>
        Nat.beq (res.getD (Nat.add (Nat.mul b (Nat.mul M N)) (Nat.add (Nat.mul i N) j)) 0)
          (Nat.mod (Nat.mul (h^b) (Nat.mul (g1^i) (g2^j))) q))))
noncomputable def EX (q M N h1 h2 g1 g2:ℕ) (res:List ℕ):Bool :=
  Qb q res &&
  Nat.beq res.length (Nat.mul 4 (Nat.mul M N)) &&
  Nat.beq (Nat.mod (h1^2) q) (Nat.mod 1 q) &&
  Nat.beq (Nat.mod (h2^2) q) (Nat.mod 1 q) &&
  Nat.beq (Nat.mod (g1^M) q) (Nat.mod 1 q) &&
  Nat.beq (Nat.mod (g2^N) q) (Nat.mod 1 q) &&
  (List.range 2).all (fun a =>
    (List.range 2).all (fun b =>
      (List.range M).all (fun i =>
        (List.range N).all (fun j =>
          Nat.beq (res.getD (Nat.add (Nat.mul (Nat.add (Nat.mul 2 a) b) (Nat.mul M N)) (Nat.add (Nat.mul i N) j)) 0)
            (Nat.mod (Nat.mul (h1^a) (Nat.mul (h2^b) (Nat.mul (g1^i) (g2^j)))) q)))))
noncomputable def zeh (q M N g1 g2:ℕ) (res:List ℕ):Bool :=
  Qb q res &&
  Nat.beq res.length (Nat.mul 4 (Nat.mul M N)) &&
  Nat.beq (Nat.mod (g1^(Nat.mul 2 M)) q) (Nat.mod 1 q) &&
  Nat.beq (Nat.mod (g2^(Nat.mul 2 N)) q) (Nat.mod 1 q) &&
  (List.range 2).all (fun a =>
    (List.range 2).all (fun b =>
      (List.range M).all (fun i =>
        (List.range N).all (fun j =>
          Nat.beq (res.getD (Nat.add (Nat.mul (Nat.add (Nat.mul 2 a) b) (Nat.mul M N)) (Nat.add (Nat.mul i N) j)) 0)
            (Nat.mod (Nat.mul (g1^(Nat.add (Nat.mul a M) i)) (g2^(Nat.add (Nat.mul b N) j))) q)))))
noncomputable def UL {g m q:ℕ} (h1:g^m % q = 1 % q) (n:ℕ) :
    g^n % q = g^(n % m) % q:=by
  conv_lhs =>
    rw [← Nat.div_add_mod n m,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod,h1,
      ← Nat.pow_mod,one_pow,← Nat.mul_mod,Nat.one_mul]
noncomputable def zka {a b:ℕ} (h:Nat.blt a b = true):a < b :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)
noncomputable def JH {a b M N:ℕ} (ha:a < M) (hb:b < N):a*N+b < M*N:=by
  have h:=Nat.mul_le_mul_right N (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at h; omega
noncomputable def Fh {a1 b1 a2 b2 N:ℕ} (hb1:b1 < N) (hb2:b2 < N)
    (h:a1*N+b1 = a2*N+b2):a1 = a2 ∧ b1 = b2:=by
  have hN:0 < N:=by omega
  have h1:=congrArg (· / N) h
  have h2:=congrArg (· % N) h
  rw [Nat.mul_comm a1 N,Nat.mul_add_div hN,Nat.div_eq_of_lt hb1,Nat.add_zero,
      Nat.mul_comm a2 N,Nat.mul_add_div hN,Nat.div_eq_of_lt hb2,Nat.add_zero] at h1
  rw [Nat.mul_comm a1 N,Nat.mul_add_mod,Nat.mod_eq_of_lt hb1,
      Nat.mul_comm a2 N,Nat.mul_add_mod,Nat.mod_eq_of_lt hb2] at h2
  exact ⟨h1,h2⟩
noncomputable def YZ {q:ℕ} {res:List ℕ} (hv:Qb q res = true) :
    res.Nodup ∧
    (∀ idx < res.length,res.getD idx 0 < q ∧ (res.getD idx 0).Coprime q) ∧
    (∀ a < q,a.Coprime q → ∃ idx < res.length,res.getD idx 0 = a):=by
  unfold Qb at hv
  simp only [Bool.and_eq_true,List.all_eq_true,List.elem_eq_mem,decide_eq_true_eq] at hv
  obtain ⟨⟨hlen,hall⟩,hcov⟩:=hv
  have hlen_eq:res.length = (JV q).length:=Nat.eq_of_beq_eq_true hlen
  have hmem_us:∀ a,a ∈ JV q ↔ a < q ∧ a.Coprime q:=by
    intro a; unfold JV
    simp only [List.mem_filter,List.mem_range,Nat.Coprime,zdU]
  have hsub1:∀ a ∈ JV q,a ∈ res:=fun a ha =>hcov a ha
  have hsub2:∀ a ∈ res,a ∈ JV q:=fun a ha =>by
    have ⟨hlt,Yf⟩:=hall a ha
    rw [hmem_us]; exact ⟨zka hlt,Nat.eq_of_beq_eq_true Yf⟩
  have hus_nd:(JV q).Nodup:=(List.nodup_range).filter _
  have hcard_eq:(JV q).toFinset.card = res.toFinset.card:=by
    congr 1; ext a; simp only [List.mem_toFinset]; exact ⟨hsub1 a,hsub2 a⟩
  have hres_nd:res.Nodup:=by
    have hded:res.dedup.length = res.length:=by
      rw [← List.card_toFinset,← hcard_eq,List.toFinset_card_of_nodup hus_nd,hlen_eq]
    have heq:res.dedup = res:=(List.dedup_sublist res).eq_of_length hded
    rw [← heq]; exact List.nodup_dedup res
  refine ⟨hres_nd,?_,?_⟩
  · intro idx zE
    have hmem:res[idx] ∈ res:=List.getElem_mem zE
    have hget:res.getD idx 0 = res[idx]:=by simp [List.getD,zE]
    rw [hget]; exact (hmem_us _).mp (hsub2 _ hmem)
  · intro a ha Yf
    have hmem:a ∈ res:=hsub1 a ((hmem_us a).mpr ⟨ha,Yf⟩)
    obtain ⟨idx,zE,hval⟩:=List.getElem_of_mem hmem
    exact ⟨idx,zE,by simp [List.getD,zE,hval]⟩
noncomputable def zmC {q ka kb:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ} {res:List ℕ}
    (hq:0 < q) (hv:Qb q res = true)
    {c:ℕ} (hc_lt:c < q) (hc_cop:c.Coprime q) (i:ℕ) :
    zi q B (Vl idxA idxB) c i =
      ∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
        if (res.getD ZW 0*res.getD Zr 0) % q = c then
          ∑ j ∈ range (i+1),
            zi q B idxA (res.getD ZW 0) j *
            zi q B idxB (res.getD Zr 0) (i - j)
        else 0:=by
  classical
  obtain ⟨hnd,hprops,hcov⟩:=YZ hv
  have huniq:∀ {ZW Zr},ZW < res.length → Zr < res.length →
      res.getD ZW 0 = res.getD Zr 0 → ZW = Zr:=by
    intro ZW Zr h1 h2 heq
    simp only [List.getD,List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2,Option.getD_some] at heq
    exact (List.Nodup.getElem_inj_iff hnd).mp heq
  simp_rw [zi]
  let eqv:=finSumFinEquiv (m:=ka) (n:=kb)
  let e:zf B (ka+kb) ≃ zf B ka × zf B kb :=
    { toFun:=fun t =>(fun a =>t (eqv (Sum.inl a)),fun b =>t (eqv (Sum.inr b)))
      invFun:=fun p x =>match eqv.symm x with | Sum.inl a =>p.1 a | Sum.inr b =>p.2 b
      left_inv:=fun t =>funext fun x =>by
        cases h:eqv.symm x with
        | inl a =>dsimp only; rw [h]; change t (eqv (Sum.inl a)) = t x; rw [← h,Equiv.apply_symm_apply]
        | inr b =>dsimp only; rw [h]; change t (eqv (Sum.inr b)) = t x; rw [← h,Equiv.apply_symm_apply]
      right_inv:=fun ⟨t1,t2⟩ =>Prod.ext (funext fun a =>by simp) (funext fun b =>by simp) }
  have hbij:(∑ t:zf B (ka+kb),if Vl idxA idxB t = i ∧ YQ t % q = c % q then 1 else 0) =
      ∑ p:zf B ka × zf B kb,
        if idxA p.1+idxB p.2 = i ∧ (YQ p.1*YQ p.2) % q = c then 1 else 0:=by
    refine Fintype.sum_equiv e _ _ fun t =>?_
    have zE:Vl idxA idxB t = idxA (e t).1+idxB (e t).2:=rfl
    have Pw:YQ t = YQ (e t).1*YQ (e t).2:=by
      unfold YQ; rw [← Equiv.prod_comp eqv,Fintype.prod_sum_type]; rfl
    rw [zE,Pw,Nat.mod_eq_of_lt hc_lt]
  rw [hbij,Fintype.sum_prod_type]
  have hrhs_pull:∀ ZW Zr,
      (if (res.getD ZW 0*res.getD Zr 0) % q = c then
        ∑ j ∈ range (i+1),
          (∑ t1:zf B ka,if idxA t1 = j ∧ YQ t1 % q = res.getD ZW 0 % q then 1 else 0) *
          (∑ t2:zf B kb,if idxB t2 = i - j ∧ YQ t2 % q = res.getD Zr 0 % q then 1 else 0)
      else 0) =
      ∑ t1:zf B ka,∑ t2:zf B kb,
        if (res.getD ZW 0*res.getD Zr 0) % q = c ∧
           idxA t1+idxB t2 = i ∧
           YQ t1 % q = res.getD ZW 0 % q ∧
           YQ t2 % q = res.getD Zr 0 % q
        then 1 else 0:=by
    intro ZW Zr
    by_cases hmul:(res.getD ZW 0*res.getD Zr 0) % q = c
    · rw [if_pos hmul]
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t1 _ =>?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t2 _ =>?_
      by_cases hle:idxA t1 ≤ i
      · rw [Finset.sum_eq_single (idxA t1)]
        · split_ifs <;> simp_all <;> omega
        · intro j _ hj; rw [if_neg (fun h =>hj h.1.symm),Nat.zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [if_neg (by omega)]
        apply Finset.sum_eq_zero; intro j hj
        have hjlt:=Finset.mem_range.mp hj
        rw [if_neg (by omega),Nat.zero_mul]
    · rw [if_neg hmul]; symm; apply Finset.sum_eq_zero; intro t1 _; apply Finset.sum_eq_zero; intro t2 _
      rw [if_neg (fun h =>hmul h.1)]
  simp_rw [hrhs_pull]
  conv_rhs =>
    arg 2; ext ZW
    rw [Finset.sum_comm]
  conv_rhs =>rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t1 _ =>?_
  conv_rhs =>
    arg 2; ext ZW
    rw [Finset.sum_comm]
  conv_rhs =>rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t2 _ =>?_
  by_cases hcond:idxA t1+idxB t2 = i ∧ (YQ t1*YQ t2) % q = c
  · rw [if_pos hcond]
    have hcop_prod:(YQ t1*YQ t2).Coprime q :=
      (coprime_mod_left_iff _ _).mp (by rw [hcond.2]; exact hc_cop)
    have ⟨hcop1,hcop2⟩:=Nat.coprime_mul_iff_left.mp hcop_prod
    have hcop1m:(YQ t1 % q).Coprime q:=(coprime_mod_left_iff _ _).mpr hcop1
    have hcop2m:(YQ t2 % q).Coprime q:=(coprime_mod_left_iff _ _).mpr hcop2
    obtain ⟨u1,hu1,hval1⟩:=hcov (YQ t1 % q) (Nat.mod_lt _ hq) hcop1m
    obtain ⟨u2,hu2,hval2⟩:=hcov (YQ t2 % q) (Nat.mod_lt _ hq) hcop2m
    symm
    rw [Finset.sum_eq_single u1]
    · rw [Finset.sum_eq_single u2]
      · rw [if_pos]
        refine ⟨?_,hcond.1,?_,?_⟩
        · rw [hval1,hval2,← Nat.mul_mod,hcond.2]
        · rw [hval1,Nat.mod_mod]
        · rw [hval2,Nat.mod_mod]
      · intro Zr hidx2 hne
        rw [if_neg]; intro h
        have hlt2:=(hprops Zr (Finset.mem_range.mp hidx2)).1
        rw [Nat.mod_eq_of_lt hlt2] at h
        exact hne (huniq (Finset.mem_range.mp hidx2) hu2 (by rw [← h.2.2.2,hval2]))
      · intro hnot; exact absurd (Finset.mem_range.mpr hu2) hnot
    · intro ZW hidx1 hne
      apply Finset.sum_eq_zero; intro Zr _
      rw [if_neg]; intro h
      have hlt1:=(hprops ZW (Finset.mem_range.mp hidx1)).1
      rw [Nat.mod_eq_of_lt hlt1] at h
      exact hne (huniq (Finset.mem_range.mp hidx1) hu1 (by rw [← h.2.2.1,hval1]))
    · intro hnot; exact absurd (Finset.mem_range.mpr hu1) hnot
  · rw [if_neg hcond]; symm
    apply Finset.sum_eq_zero; intro ZW hidx1
    apply Finset.sum_eq_zero; intro Zr hidx2
    rw [if_neg]; intro h
    have hlt1:=(hprops ZW (Finset.mem_range.mp hidx1)).1
    have hlt2:=(hprops Zr (Finset.mem_range.mp hidx2)).1
    rw [Nat.mod_eq_of_lt hlt1] at h
    rw [Nat.mod_eq_of_lt hlt2] at h
    apply hcond
    refine ⟨h.2.1,?_⟩
    rw [Nat.mul_mod,h.2.2.1,h.2.2.2,h.1]
noncomputable def zk6 {q s ka kb La Lb Lc:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ} {res:List ℕ}
    (hq:0 < q)
    (hLa:Lc ≤ La ∨ ∀ a i,La ≤ i → zi q B idxA a i = 0)
    (hLb:Lc ≤ Lb ∨ ∀ a i,Lb ≤ i → zi q B idxB a i = 0)
    (KV:∀ a i,i < Lc → zi q B (Vl idxA idxB) a i < 2^zV s)
    (hv:Qb q res = true)
    {c:ℕ} (hc_lt:c < q) (hc_cop:c.Coprime q) :
    (∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
      if (res.getD ZW 0*res.getD Zr 0) % q = c then
        word (2^zV s) La (zi q B idxA (res.getD ZW 0)) *
        word (2^zV s) Lb (zi q B idxB (res.getD Zr 0))
      else 0) % 2^(Lc*zV s) =
    word (2^zV s) Lc (zi q B (Vl idxA idxB) c):=by
  set W:=zV s
  set pairs:=(range res.length ×ˢ range res.length).filter (fun p =>(res.getD p.1 0*res.getD p.2 0) % q = c)
  have hsum_pairs:(∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
      if (res.getD ZW 0*res.getD Zr 0) % q = c then
        word (2^W) La (zi q B idxA (res.getD ZW 0)) *
        word (2^W) Lb (zi q B idxB (res.getD Zr 0))
      else 0) =
      ∑ p ∈ pairs,
        word (2^W) La (zi q B idxA (res.getD p.1 0)) *
        word (2^W) Lb (zi q B idxB (res.getD p.2 0)):=by
    rw [Finset.sum_filter,Finset.sum_product]
  have hconv_eq:∀ t < Lc,
      (∑ p ∈ pairs,∑ u ∈ range (t+1),
        (if u < La then zi q B idxA (res.getD p.1 0) u else 0) *
        (if t - u < Lb then zi q B idxB (res.getD p.2 0) (t - u) else 0)) =
      zi q B (Vl idxA idxB) c t:=by
    intro t ht
    rw [zmC hq hv hc_lt hc_cop t,Finset.sum_filter,Finset.sum_product]
    refine Finset.sum_congr rfl fun ZW _ =>Finset.sum_congr rfl fun Zr _ =>?_
    split_ifs with hmul
    · refine Finset.sum_congr rfl fun u hu =>?_
      have hult:=Finset.mem_range.mp hu
      have hA:(if u < La then zi q B idxA (res.getD ZW 0) u else 0) =
          zi q B idxA (res.getD ZW 0) u:=by
        split_ifs with h
        · rfl
        · rcases hLa with hle | h0
          · omega
          · exact (h0 _ u (by omega)).symm
      have hB:(if t - u < Lb then zi q B idxB (res.getD Zr 0) (t - u) else 0) =
          zi q B idxB (res.getD Zr 0) (t - u):=by
        split_ifs with h
        · rfl
        · rcases hLb with hle | h0
          · omega
          · exact (h0 _ (t - u) (by omega)).symm
      rw [hA,hB]
    · rfl
  have hconv_lt:∀ t < Lc,
      (∑ p ∈ pairs,∑ u ∈ range (t+1),
        (if u < La then zi q B idxA (res.getD p.1 0) u else 0) *
        (if t - u < Lb then zi q B idxB (res.getD p.2 0) (t - u) else 0)) < 2^W:=by
    intro t ht; rw [hconv_eq t ht]; exact KV c t ht
  rw [hsum_pairs,Nat.mul_comm Lc W,pow_mul,zxa pairs _ _ hconv_lt]
  exact zT fun t ht =>hconv_eq t ht
noncomputable def zd8 {q s ka kb La Lb S:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ}
    (KT:∀ a i,i < La → zi q B idxA a i < 2^zV s)
    (KU:∀ a i,i < Lb → zi q B idxB a i < 2^zV s)
    (hS:La+Lb+1 ≤ S)
    {α:Type} (T:Finset α) (hcard:T.card < 2^zV s) (u v:α → ℕ) :
    (∑ t ∈ T,word (2^zV s) La (zi q B idxA (u t)) *
              word (2^zV s) Lb (zi q B idxB (v t))) < 2^(S*zV s):=by
  set W:=zV s
  have h1:∀ t ∈ T,word (2^W) La (zi q B idxA (u t)) < (2^W)^La:=fun t _ =>
    QD (2^W) La _ (Nat.two_pow_pos W) (fun i hi =>KT (u t) i hi)
  have h2:∀ t ∈ T,word (2^W) Lb (zi q B idxB (v t)) < (2^W)^Lb:=fun t _ =>
    QD (2^W) Lb _ (Nat.two_pow_pos W) (fun i hi =>KU (v t) i hi)
  have Pw:∀ t ∈ T,word (2^W) La (zi q B idxA (u t)) *
      word (2^W) Lb (zi q B idxB (v t)) ≤ (2^W)^(La+Lb):=fun t ht =>by
    rw [pow_add]; exact (Nat.mul_lt_mul'' (h1 t ht) (h2 t ht)).le
  calc _ ≤ ∑ _t ∈ T,(2^W)^(La+Lb):=Finset.sum_le_sum Pw
    _ = T.card*(2^W)^(La+Lb):=by simp
    _ < (2^W)*(2^W)^(La+Lb):=Nat.mul_lt_mul_of_pos_right hcard (Nat.pow_pos (Nat.two_pow_pos W))
    _ = (2^W)^(La+Lb+1):=by rw [pow_succ']
    _ ≤ (2^W)^S:=Nat.pow_le_pow_right (Nat.two_pow_pos W) hS
    _ = 2^(S*W):=by rw [← pow_mul,Nat.mul_comm]
noncomputable def Vh {q d:ℕ} (hq:ScanData.EffMod q)
    (VD:zo (scaleOf q) 1 ≤ 2^d) {res:List ℕ}
    (Qd:res.all (fun a =>Nat.blt a q && Nat.beq (Nat.gcd a q) 1) = true) :
    zS q (scaleOf q) (index (zc (scaleOf q)):zf B 1 → ℕ) (zo (scaleOf q) 1) res (QY q d (zV (scaleOf q)) res):=by
  unfold QY zS
  rw [zbk]
  refine ⟨List.length_map ..,fun idx zE =>?_⟩
  simp only [List.getD,List.getElem?_map,List.getElem?_eq_getElem zE,Option.map_some,Option.getD_some]
  have hmem:res[idx] ∈ res:=List.getElem_mem zE
  rw [List.all_eq_true] at Qd
  obtain ⟨hlt,Yf⟩:=Bool.and_eq_true_iff.mp (Qd res[idx] hmem)
  have ha_lt:res[idx] < q:=zka hlt
  have ha_cop:res[idx].Coprime q:=Nat.eq_of_beq_eq_true Yf
  have hW:2*8 ≤ zV (scaleOf q):=by unfold zV; split_ifs <;> decide
  have hL:zo (scaleOf q) 1 = zw/scaleOf q:=by simp [zo]
  rw [IS hq ha_lt ha_cop,← hL,Z9 VD,
    zt8 d 8 (zV (scaleOf q)) (by decide) hW _ (fun i _ =>by
      split_ifs with hi
      · exact Pf hq ha_lt (by rw [← hL]; exact hi)
      · decide),
    ← Z9 VD]
  exact zT fun i _ =>(It q B (zc (scaleOf q)) 1 res[idx] i).symm
noncomputable def zqF {q s k L L':ℕ} {idx:zf B k → ℕ} {res xs:List ℕ}
    (hL':L' ≤ L)
    (YX:∀ a i,i < L → zi q B idx a i < 2^zV s)
    (h:zS q s idx L res xs) :
    zS q s idx L' res (zs (zV s) L' xs):=by
  unfold zs zS
  rw [bindN_eq]
  refine ⟨by rw [List.length_map,h.1],fun i hi =>?_⟩
  have hx:i < xs.length:=by rw [h.1]; exact hi
  have hget:(xs.map fun x =>Nat.land x (Nat.sub (Nat.shiftLeft 1 (Nat.mul L' (zV s))) 1)).getD i 0 =
      Nat.land (xs.getD i 0) (Nat.sub (Nat.shiftLeft 1 (Nat.mul L' (zV s))) 1):=by
    simp only [List.getD,List.getElem?_map,List.getElem?_eq_getElem hx,Option.map_some,Option.getD_some]
  rw [hget,h.2 i hi,show Nat.mul L' (zV s) = Nat.mul (zV s) L' from Nat.mul_comm _ _,
    K5 _ (fun j hj =>YX (res.getD i 0) j hj)]
  exact zT fun j hj =>by rw [if_pos (by omega)]
noncomputable def zqE {q s k d L:ℕ} {idx:zf B k → ℕ} {res xs:List ℕ}
    (h2L:2*L ≤ 2^(d+1))
    (hsum_lt:∀ a i,i < L → zi q B (FO idx) a i < 2^zV s)
    (h:zS q s idx (2*L) res xs) :
    zS q s (FO idx) L res (zG d (zV s) xs):=by
  unfold zG zS
  rw [zbk,bindN_eq]
  have hW:0 < zV s:=by unfold zV; split_ifs <;> decide
  refine ⟨by rw [List.length_map,h.1],fun i hi =>?_⟩
  have hx:i < xs.length:=by rw [h.1]; exact hi
  have hget:(xs.map (zbC (zV s) (Vn d (Nat.mul 2 (zV s)) (Nat.mul 2 (zV s)))
      (Yj d (Nat.mul 2 (zV s)) (zV s)))).getD i 0 =
      zbC (zV s) (Vn d (Nat.mul 2 (zV s)) (Nat.mul 2 (zV s)))
        (Yj d (Nat.mul 2 (zV s)) (zV s)) (xs.getD i 0):=by
    simp only [List.getD,List.getElem?_map,List.getElem?_eq_getElem hx,Option.map_some,Option.getD_some]
  rw [hget,h.2 i hi,znO hW h2L _ (fun j hj =>by
    rw [← zgD]; exact hsum_lt (res.getD i 0) j hj)]
  exact zT fun j _ =>(zgD q idx (res.getD i 0) j).symm
noncomputable def Ut (a b:ℕ) (f:ℕ → ℕ) :
    ∑ idx ∈ range (a*b),f idx = ∑ i ∈ range a,∑ j ∈ range b,f (i*b+j):=by
  induction a with
  | zero =>simp
  | succ a ih =>rw [Nat.succ_mul,Finset.sum_range_add,Finset.sum_range_succ,ih]
noncomputable def zcc (M N:ℕ) (A B:ℕ → ℕ → ℕ) (r c:ℕ) :
    Z6 M N A B r c =
      ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,
        if i1+i2 = r ∧ j1+j2 = c then A i1 j1*B i2 j2 else 0:=by
  unfold Z6
  refine Finset.sum_congr rfl fun i1 _ =>?_
  have hpush:∀ i2 ∈ range M,
      (if i1+i2 = r then ∑ j1 ∈ range N,∑ j2 ∈ range N,if j1+j2 = c then A i1 j1*B i2 j2 else 0 else 0) =
      ∑ j1 ∈ range N,∑ j2 ∈ range N,if i1+i2 = r ∧ j1+j2 = c then A i1 j1*B i2 j2 else 0:=by
    intro i2 _
    by_cases h:i1+i2 = r
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun j1 _ =>Finset.sum_congr rfl fun j2 _ =>by simp only [h,true_and]
    · rw [if_neg h]; symm
      apply Finset.sum_eq_zero; intro j1 _; apply Finset.sum_eq_zero; intro j2 _
      rw [if_neg (fun hc =>h hc.1)]
  rw [Finset.sum_congr rfl hpush,Finset.sum_comm]
noncomputable def VE {M r:ℕ} (hM:0 < M) (hr:r < 2*M) :
    (r < M ∧ r % M = r) ∨ (M ≤ r ∧ r % M = r - M):=by
  by_cases h:r < M
  · exact Or.inl ⟨h,Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨by omega,?_⟩
    have:=Nat.mod_eq_sub_mod (by omega:M ≤ r)
    rw [this,Nat.mod_eq_of_lt (by omega)]
noncomputable def zub {q s ka kb La Lb Lc M N S g1 g2:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ}
    {isSq:Bool} {res xs ys:List ℕ}
    (hq:0 < q)
    (hM:1 ≤ M) (hN:1 ≤ N) (Jl:M < 256) (JM:N < 256) (hMN:M*N < 2^zV s)
    (KT:∀ a i,i < La → zi q B idxA a i < 2^zV s)
    (KU:∀ a i,i < Lb → zi q B idxB a i < 2^zV s)
    (KV:∀ a i,i < Lc → zi q B (Vl idxA idxB) a i < 2^zV s)
    (hLa:Lc ≤ La ∨ ∀ a i,La ≤ i → zi q B idxA a i = 0)
    (hLb:Lc ≤ Lb ∨ ∀ a i,Lb ≤ i → zi q B idxB a i = 0)
    (hS:La+Lb+1 ≤ S) (Vv:Lc ≤ S)
    (hsq:isSq = true → ys = xs)
    (hv:JA q M N g1 g2 res = true)
    (hx:zS q s idxA La res xs) (hy:zS q s idxB Lb res ys) :
    zS q s (Vl idxA idxB) Lc res (Yp (zV s) M N S Lc isSq xs ys):=by
  unfold JA at hv
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at hv
  obtain ⟨⟨⟨⟨hvu,hlen⟩,hg1⟩,hg2⟩,htab⟩:=hv
  have hres_len:res.length = M*N:=Nat.eq_of_beq_eq_true hlen
  have hg1':g1^M % q = 1 % q:=Nat.eq_of_beq_eq_true hg1
  have hg2':g2^N % q = 1 % q:=Nat.eq_of_beq_eq_true hg2
  have hres_eq:∀ i < M,∀ j < N,res.getD (i*N+j) 0 = (g1^i*g2^j) % q:=fun i hi j hj =>
    Nat.eq_of_beq_eq_true (htab i hi j hj)
  have hmul_idx:∀ i1 < M,∀ j1 < N,∀ i2 < M,∀ j2 < N,
      (res.getD (i1*N+j1) 0*res.getD (i2*N+j2) 0) % q =
        res.getD (((i1+i2) % M)*N+(j1+j2) % N) 0:=by
    intro i1 hi1 j1 hj1 i2 hi2 j2 hj2
    rw [hres_eq i1 hi1 j1 hj1,hres_eq i2 hi2 j2 hj2,
      hres_eq ((i1+i2) % M) (Nat.mod_lt _ (by omega)) ((j1+j2) % N) (Nat.mod_lt _ (by omega))]
    rw [← Nat.mul_mod,show g1^i1*g2^j1*(g1^i2*g2^j2) = g1^(i1+i2)*g2^(j1+j2) by
      rw [pow_add,pow_add]; ring]
    rw [Nat.mul_mod,UL hg1',UL hg2',← Nat.mul_mod]
  set W:=zV s
  set st:=S*W
  have KE:0 < W:=by unfold W zV; split_ifs <;> decide
  have zpK:0 < S:=by omega
  have hst:0 < st:=Nat.mul_pos zpK KE
  let fA:ℕ → ℕ → ℕ:=fun i j =>xs.getD (i*N+j) 0
  let fB:ℕ → ℕ → ℕ:=fun i j =>ys.getD (i*N+j) 0
  have zoX:∀ i < M,∀ j < N,fA i j = word (2^W) La (zi q B idxA (res.getD (i*N+j) 0)):=fun i hi j hj =>
    hx.2 (i*N+j) (by rw [hres_len]; exact JH hi hj)
  have zo0:∀ i < M,∀ j < N,fB i j = word (2^W) Lb (zi q B idxB (res.getD (i*N+j) 0)):=fun i hi j hj =>
    hy.2 (i*N+j) (by rw [hres_len]; exact JH hi hj)
  have hpackA:Yi st M N xs = Vj st M N fA :=
    zdY st M N xs (by omega) (by omega) (by rw [hx.1,hres_len])
  have hpackB:Yi st M N ys = Vj st M N fB :=
    zdY st M N ys (by omega) (by omega) (by rw [hy.1,hres_len])
  have Pw:(if isSq then Nat.mul (Yi st M N xs) (Yi st M N xs)
      else Nat.mul (Yi st M N xs) (Yi st M N ys)) = Vt st M N (Z6 M N fA fB):=by
    cases isSq
    · simp only [Bool.false_eq_true,↓reduceIte,Zh,hpackA,hpackB]
      exact zbf st M N hN fA fB
    · have hyx:=hsq rfl
      have zo1:fB = fA:=by funext i j; simp [fA,fB,hyx]
      simp only [↓reduceIte,Zh,hpackA,zo1]
      exact zbf st M N hN fA fA
  let F:=Z6 M N fA fB
  have zpe:∀ (Pset:Finset ((ℕ × ℕ) × (ℕ × ℕ))),
      (∀ x ∈ Pset,x.1.1 < M ∧ x.1.2 < N ∧ x.2.1 < M ∧ x.2.2 < N) →
      Pset.card ≤ M*N →
      (∑ x ∈ Pset,fA x.1.1 x.1.2*fB x.2.1 x.2.2) < 2^st:=by
    intro Pset hP hcard
    have hrew:(∑ x ∈ Pset,fA x.1.1 x.1.2*fB x.2.1 x.2.2) =
        ∑ x ∈ Pset,word (2^W) La (zi q B idxA (res.getD (x.1.1*N+x.1.2) 0)) *
                    word (2^W) Lb (zi q B idxB (res.getD (x.2.1*N+x.2.2) 0)):=by
      refine Finset.sum_congr rfl fun x hxP =>?_
      obtain ⟨h1,h2,h3,h4⟩:=hP x hxP
      rw [zoX _ h1 _ h2,zo0 _ h3 _ h4]
    rw [hrew]
    exact zd8 KT KU hS Pset (hcard.trans_lt hMN) _ _
  have hsum_fold:∀ i < M,∀ j < N,
      (F i j+F (M+i) j)+(if j < N - 1 then F i (N+j)+F (M+i) (N+j) else 0) =
        ∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
          if (res.getD ZW 0*res.getD Zr 0) % q = res.getD (i*N+j) 0 then
            xs.getD ZW 0*ys.getD Zr 0
          else 0:=by
    intro i hi j hj
    have hrew_F:∀ r c,F r c =
        ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,
          if i1+i2 = r ∧ j1+j2 = c then fA i1 j1*fB i2 j2 else 0 :=
      zcc M N fA fB
    have hrew_rhs:(∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
        if (res.getD ZW 0*res.getD Zr 0) % q = res.getD (i*N+j) 0 then xs.getD ZW 0*ys.getD Zr 0 else 0) =
        ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,
          if (i1+i2) % M = i ∧ (j1+j2) % N = j then fA i1 j1*fB i2 j2 else 0:=by
      rw [hres_len,Ut M N]
      refine Finset.sum_congr rfl fun i1 hi1 =>Finset.sum_congr rfl fun j1 hj1 =>?_
      rw [Ut M N]
      refine Finset.sum_congr rfl fun i2 hi2 =>Finset.sum_congr rfl fun j2 hj2 =>?_
      have hi1':=Finset.mem_range.mp hi1; have hj1':=Finset.mem_range.mp hj1
      have hi2':=Finset.mem_range.mp hi2; have hj2':=Finset.mem_range.mp hj2
      rw [hmul_idx i1 hi1' j1 hj1' i2 hi2' j2 hj2']
      have hnd:=(YZ hvu).1
      have hiff:res.getD (((i1+i2) % M)*N+(j1+j2) % N) 0 = res.getD (i*N+j) 0 ↔
          (i1+i2) % M = i ∧ (j1+j2) % N = j:=by
        have hlt1:((i1+i2) % M)*N+(j1+j2) % N < res.length:=by
          rw [hres_len]; exact JH (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        have hlt2:i*N+j < res.length:=by rw [hres_len]; exact JH hi hj
        simp only [List.getD,List.getElem?_eq_getElem hlt1,List.getElem?_eq_getElem hlt2,Option.getD_some,
          List.Nodup.getElem_inj_iff hnd]
        exact ⟨Fh (Nat.mod_lt _ (by omega)) hj,fun ⟨h1,h2⟩ =>by rw [h1,h2]⟩
      by_cases hc:(i1+i2) % M = i ∧ (j1+j2) % N = j
      · rw [if_pos (hiff.mpr hc),if_pos hc]
      · rw [if_neg (fun h =>hc (hiff.mp h)),if_neg hc]
    rw [hrew_rhs,hrew_F i j,hrew_F (M+i) j]
    have hsplit_if:(if j < N - 1 then F i (N+j)+F (M+i) (N+j) else 0) =
        ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,
          if j < N - 1 ∧ (i1+i2 = i ∨ i1+i2 = M+i) ∧ j1+j2 = N+j then fA i1 j1*fB i2 j2 else 0:=by
      split_ifs with hj'
      · rw [hrew_F i (N+j),hrew_F (M+i) (N+j)]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i1 _ =>Finset.sum_congr rfl fun j1 _ =>
          Finset.sum_congr rfl fun i2 _ =>Finset.sum_congr rfl fun j2 _ =>?_
        have hM0:M ≠ 0:=by omega
        by_cases h1:i1+i2 = i <;> by_cases h2:i1+i2 = M+i <;> by_cases h3:j1+j2 = N+j <;>
          simp [hj',h1,h2,h3,hM0] <;> try omega
      · symm; repeat (apply Finset.sum_eq_zero; intro _ _); simp [hj']
    rw [hsplit_if]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i1 hi1 =>Finset.sum_congr rfl fun j1 hj1 =>
      Finset.sum_congr rfl fun i2 hi2 =>Finset.sum_congr rfl fun j2 hj2 =>?_
    have hi1':=Finset.mem_range.mp hi1; have hj1':=Finset.mem_range.mp hj1
    have hi2':=Finset.mem_range.mp hi2; have hj2':=Finset.mem_range.mp hj2
    have hM0:M ≠ 0:=by omega
    have hN0:N ≠ 0:=by omega
    have hmi:=VE (by omega:0 < M) (by omega:i1+i2 < 2*M)
    have hmj:=VE (by omega:0 < N) (by omega:j1+j2 < 2*N)
    rcases hmi with ⟨hlti,hqi⟩ | ⟨hgei,hqi⟩ <;> rcases hmj with ⟨hltj,hqj⟩ | ⟨hgej,hqj⟩
    · rw [hqi,hqj]
      have hneM:i1+i2 ≠ M+i:=by omega
      have hneN:j1+j2 ≠ N+j:=by omega
      by_cases h1:i1+i2 = i <;> by_cases h2:j1+j2 = j <;>
        simp [h1,h2,hneM,hneN,hM0,hN0]
    · rw [hqi,hqj]
      have hneM:i1+i2 ≠ M+i:=by omega
      have hneJ:j1+j2 ≠ j:=by omega
      have hiffJ:j1+j2 - N = j ↔ j1+j2 = N+j:=by omega
      have hltN:j1+j2 = N+j → j < N - 1:=by omega
      by_cases h1:i1+i2 = i <;> by_cases h2:j1+j2 = N+j
      · have h3:=hltN h2; simp [h1,h2,h3,hneM,hneJ,hM0,hN0,hiffJ.mpr h2]
      · simp [h1,h2,hneM,hneJ,hM0,hN0,show j1+j2 - N ≠ j by omega]
      · have h3:=hltN h2; simp [h1,h2,h3,hneM,hneJ,hM0,hN0,hiffJ.mpr h2]
      · simp [h1,h2,hneM,hneJ,hM0,hN0,show j1+j2 - N ≠ j by omega]
    · rw [hqi,hqj]
      have hneI:i1+i2 ≠ i:=by omega
      have hneN:j1+j2 ≠ N+j:=by omega
      have hiffI:i1+i2 - M = i ↔ i1+i2 = M+i:=by omega
      by_cases h1:i1+i2 = M+i <;> by_cases h2:j1+j2 = j
      · simp [h1,h2,hneI,hneN,hM0,hN0,hiffI.mpr h1]
      · simp [h1,h2,hneI,hneN,hM0,hN0,hiffI.mpr h1]
      · simp [h1,h2,hneI,hneN,hM0,hN0,show i1+i2 - M ≠ i by omega]
      · simp [h1,h2,hneI,hneN,hM0,hN0,show i1+i2 - M ≠ i by omega]
    · rw [hqi,hqj]
      have hneI:i1+i2 ≠ i:=by omega
      have hneJ:j1+j2 ≠ j:=by omega
      have hiffI:i1+i2 - M = i ↔ i1+i2 = M+i:=by omega
      have hiffJ:j1+j2 - N = j ↔ j1+j2 = N+j:=by omega
      have hltN:j1+j2 = N+j → j < N - 1:=by omega
      by_cases h1:i1+i2 = M+i <;> by_cases h2:j1+j2 = N+j
      · have h3:=hltN h2; simp [h1,h2,h3,hneI,hneJ,hM0,hN0,hiffI.mpr h1,hiffJ.mpr h2]
      · simp [h1,h2,hneI,hneJ,hM0,hN0,show j1+j2 - N ≠ j by omega]
      · simp [h1,h2,hneI,hneJ,hM0,hN0,show i1+i2 - M ≠ i by omega]
      · simp [h1,h2,hneI,hneJ,hM0,hN0,show i1+i2 - M ≠ i by omega,show j1+j2 - N ≠ j by omega]
  have Iw:∀ r < 2*M,∀ c < 2*N - 1,F r c < 2^st:=by
    intro r hr c hc
    have hle:F r c ≤ (F (r % M) (c % N)+F (M+r % M) (c % N)) +
        (if c % N < N - 1 then F (r % M) (N+c % N)+F (M+r % M) (N+c % N) else 0):=by
      rcases VE (by omega:0 < M) hr with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
        rcases VE (by omega:0 < N) (by omega:c < 2*N) with ⟨h3,h4⟩ | ⟨h3,h4⟩
      · rw [h2,h4]; omega
      · rw [h2,h4,if_pos (by omega),show N+(c - N) = c by omega]; omega
      · rw [h2,h4,show M+(r - M) = r by omega]; omega
      · rw [h2,h4,if_pos (by omega),show M+(r - M) = r by omega,show N+(c - N) = c by omega]; omega
    have hlt_full:(F (r % M) (c % N)+F (M+r % M) (c % N)) +
        (if c % N < N - 1 then F (r % M) (N+c % N)+F (M+r % M) (N+c % N) else 0) < 2^st:=by
      rw [hsum_fold _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega))]
      set Pset:=((range M ×ˢ range N) ×ˢ (range M ×ˢ range N)).filter
        (fun x =>(x.1.1+x.2.1) % M = r % M ∧ (x.1.2+x.2.2) % N = c % N)
      have hcard_le:Pset.card ≤ M*N:=by
        have hinj:∀ x ∈ Pset,∀ y ∈ Pset,x.1 = y.1 → x = y:=by
          intro x hx y hy heq
          simp only [Pset,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hx hy
          have h1:x.2.1 = y.2.1:=by
            have:=congrArg Prod.fst heq
            have ha:=VE (by omega:0 < M) (by omega:x.1.1+x.2.1 < 2*M)
            have hb:=VE (by omega:0 < M) (by omega:y.1.1+y.2.1 < 2*M)
            omega
          have h2:x.2.2 = y.2.2:=by
            have:=congrArg Prod.snd heq
            have ha:=VE (by omega:0 < N) (by omega:x.1.2+x.2.2 < 2*N)
            have hb:=VE (by omega:0 < N) (by omega:y.1.2+y.2.2 < 2*N)
            omega
          exact Prod.ext heq (Prod.ext h1 h2)
        have Qm:Pset.image Prod.fst ⊆ range M ×ˢ range N:=by
          intro p hp; obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card Qm).trans (by simp)
      have hrew:(∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
          if (res.getD ZW 0*res.getD Zr 0) % q = res.getD ((r % M)*N+c % N) 0 then xs.getD ZW 0*ys.getD Zr 0 else 0) =
          ∑ x ∈ Pset,fA x.1.1 x.1.2*fB x.2.1 x.2.2:=by
        rw [Finset.sum_filter,Finset.sum_product,Finset.sum_product]
        rw [hres_len,Ut M N]
        refine Finset.sum_congr rfl fun i1 hi1 =>Finset.sum_congr rfl fun j1 hj1 =>?_
        rw [Ut M N,Finset.sum_product]
        refine Finset.sum_congr rfl fun i2 hi2 =>Finset.sum_congr rfl fun j2 hj2 =>?_
        have hi1':=Finset.mem_range.mp hi1; have hj1':=Finset.mem_range.mp hj1
        have hi2':=Finset.mem_range.mp hi2; have hj2':=Finset.mem_range.mp hj2
        rw [hmul_idx i1 hi1' j1 hj1' i2 hi2' j2 hj2']
        have hnd:=(YZ hvu).1
        have hlt1:((i1+i2) % M)*N+(j1+j2) % N < res.length:=by
          rw [hres_len]; exact JH (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        have hlt2:(r % M)*N+c % N < res.length:=by
          rw [hres_len]; exact JH (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        simp only [List.getD,List.getElem?_eq_getElem hlt1,List.getElem?_eq_getElem hlt2,Option.getD_some,
          List.Nodup.getElem_inj_iff hnd]
        have hiff:((i1+i2) % M)*N+(j1+j2) % N = (r % M)*N+c % N ↔
            (i1+i2) % M = r % M ∧ (j1+j2) % N = c % N :=
          ⟨Fh (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),fun ⟨h1,h2⟩ =>by rw [h1,h2]⟩
        by_cases hc':(i1+i2) % M = r % M ∧ (j1+j2) % N = c % N
        · rw [if_pos (hiff.mpr hc'),if_pos hc']; rfl
        · rw [if_neg (fun h =>hc' (hiff.mp h)),if_neg hc']
      rw [hrew]
      exact zpe Pset (fun x hxP =>by
        simp only [Pset,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hxP
        exact ⟨hxP.1.1.1,hxP.1.1.2,hxP.1.2.1,hxP.1.2.2⟩) hcard_le
    exact lt_of_le_of_lt hle hlt_full
  have ziO:∀ i < M,∀ c < 2*N - 1,F i c+F (M+i) c < 2^st:=by
    intro i hi c hc
    have hle:F i c+F (M+i) c ≤ (F i (c % N)+F (M+i) (c % N)) +
        (if c % N < N - 1 then F i (N+c % N)+F (M+i) (N+c % N) else 0):=by
      rcases VE (by omega:0 < N) (by omega:c < 2*N) with ⟨h3,h4⟩ | ⟨h3,h4⟩
      · rw [h4]; omega
      · rw [h4,if_pos (by omega),show N+(c - N) = c by omega]; omega
    have hlt_full:(F i (c % N)+F (M+i) (c % N)) +
        (if c % N < N - 1 then F i (N+c % N)+F (M+i) (N+c % N) else 0) < 2^st:=by
      have h1:=Iw i (by omega) (c % N) (by have:=Nat.mod_lt c (by omega:0 < N); omega)
      rw [hsum_fold i hi (c % N) (Nat.mod_lt _ (by omega))]
      set Pset:=(range res.length ×ˢ range res.length).filter
        (fun p =>(res.getD p.1 0*res.getD p.2 0) % q = res.getD (i*N+c % N) 0)
      have hsum_eq:(∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
          if (res.getD ZW 0*res.getD Zr 0) % q = res.getD (i*N+c % N) 0 then xs.getD ZW 0*ys.getD Zr 0 else 0) =
          ∑ p ∈ Pset,word (2^W) La (zi q B idxA (res.getD p.1 0)) *
                      word (2^W) Lb (zi q B idxB (res.getD p.2 0)):=by
        rw [Finset.sum_filter,Finset.sum_product]
        refine Finset.sum_congr rfl fun ZW h1 =>Finset.sum_congr rfl fun Zr h2 =>?_
        split_ifs
        · rw [hx.2 ZW (Finset.mem_range.mp h1),hy.2 Zr (Finset.mem_range.mp h2)]
        · rfl
      have hcard_le:Pset.card ≤ res.length:=by
        have hinj:∀ p ∈ Pset,∀ p' ∈ Pset,p.1 = p'.1 → p = p':=by
          intro p hp p' hp' h1
          simp only [Pset,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp hp'
          have hq1:=(YZ hvu).2.1 p.1 hp.1.1
          have hq2:=(YZ hvu).2.1 p.2 hp.1.2
          have hq2':=(YZ hvu).2.1 p'.2 hp'.1.2
          have Ye:(res.getD p.1 0*res.getD p.2 0) % q = (res.getD p.1 0*res.getD p'.2 0) % q:=by
            rw [hp.2,h1,hp'.2]
          have hcong:res.getD p.1 0*res.getD p.2 0 ≡ res.getD p.1 0*res.getD p'.2 0 [MOD q]:=Ye
          have hcancel:=Nat.ModEq.cancel_left_of_coprime hq1.2.symm hcong
          have heq_val:res.getD p.2 0 = res.getD p'.2 0:=by
            change res.getD p.2 0 % q = res.getD p'.2 0 % q at hcancel
            rwa [Nat.mod_eq_of_lt hq2.1,Nat.mod_eq_of_lt hq2'.1] at hcancel
          have hnd:=(YZ hvu).1
          simp only [List.getD,List.getElem?_eq_getElem hp.1.2,List.getElem?_eq_getElem hp'.1.2,Option.getD_some,
            List.Nodup.getElem_inj_iff hnd] at heq_val
          exact Prod.ext h1 heq_val
        have Qm:Pset.image Prod.fst ⊆ range res.length:=by
          intro a ha; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card Qm).trans (by simp)
      rw [hsum_eq]
      exact zd8 KT KU hS Pset
        (hcard_le.trans_lt (by rw [hres_len]; exact hMN)) _ _
    exact lt_of_le_of_lt hle hlt_full
  have hfold_lt:∀ i < M,∀ j < N,
      (F i j+F (M+i) j)+(if j < N - 1 then F i (N+j)+F (M+i) (N+j) else 0) < 2^st:=by
    intro i hi j hj
    rw [hsum_fold i hi j hj]
    set Pset:=(range res.length ×ˢ range res.length).filter
      (fun p =>(res.getD p.1 0*res.getD p.2 0) % q = res.getD (i*N+j) 0)
    have hsum_eq:(∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
        if (res.getD ZW 0*res.getD Zr 0) % q = res.getD (i*N+j) 0 then xs.getD ZW 0*ys.getD Zr 0 else 0) =
        ∑ p ∈ Pset,word (2^W) La (zi q B idxA (res.getD p.1 0)) *
                    word (2^W) Lb (zi q B idxB (res.getD p.2 0)):=by
      rw [Finset.sum_filter,Finset.sum_product]
      refine Finset.sum_congr rfl fun ZW h1 =>Finset.sum_congr rfl fun Zr h2 =>?_
      split_ifs
      · rw [hx.2 ZW (Finset.mem_range.mp h1),hy.2 Zr (Finset.mem_range.mp h2)]
      · rfl
    have hcard_le:Pset.card ≤ res.length:=by
      have hinj:∀ p ∈ Pset,∀ p' ∈ Pset,p.1 = p'.1 → p = p':=by
        intro p hp p' hp' h1
        simp only [Pset,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp hp'
        have hq1:=(YZ hvu).2.1 p.1 hp.1.1
        have hq2:=(YZ hvu).2.1 p.2 hp.1.2
        have hq2':=(YZ hvu).2.1 p'.2 hp'.1.2
        have hcong:res.getD p.1 0*res.getD p.2 0 ≡ res.getD p.1 0*res.getD p'.2 0 [MOD q]:=by
          change (res.getD p.1 0*res.getD p.2 0) % q = (res.getD p.1 0*res.getD p'.2 0) % q
          rw [hp.2,h1,hp'.2]
        have hcancel:=Nat.ModEq.cancel_left_of_coprime hq1.2.symm hcong
        have heq_val:res.getD p.2 0 = res.getD p'.2 0:=by
          change res.getD p.2 0 % q = res.getD p'.2 0 % q at hcancel
          rwa [Nat.mod_eq_of_lt hq2.1,Nat.mod_eq_of_lt hq2'.1] at hcancel
        have hnd:=(YZ hvu).1
        simp only [List.getD,List.getElem?_eq_getElem hp.1.2,List.getElem?_eq_getElem hp'.1.2,Option.getD_some,
          List.Nodup.getElem_inj_iff hnd] at heq_val
        exact Prod.ext h1 heq_val
      have Qm:Pset.image Prod.fst ⊆ range res.length:=by
        intro a ha; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card Qm).trans (by simp)
    rw [hsum_eq]
    exact zd8 KT KU hS Pset
      (hcard_le.trans_lt (by rw [hres_len]; exact hMN)) _ _
  unfold Yp Iv
  have hst_eq:Nat.mul S W = st:=rfl
  have I7:Nat.mul Lc W = Lc*W:=rfl
  simp only [bindN_eq,E1,hst_eq,I7]
  rw [Pw]
  have ⟨hlo,hhi⟩:=UK F Iw
  rw [hlo,hhi,Zg,Uv,
    zcb hM hN (Nat.mul_le_mul_right W Vv),
    UN hst (Nat.mul_le_mul_right W Vv) hN Jl JM _ _
      (fun i hi c hc =>⟨ziO i hi c hc,ziO i hi c hc⟩) hfold_lt]
  refine ⟨by simp [hres_len],fun idx zE =>?_⟩
  have hidxMN:idx < M*N:=by rw [← hres_len]; exact zE
  have hdivM:idx/N < M:=(Nat.div_lt_iff_lt_mul (by omega)).mpr hidxMN
  have hmodN:idx % N < N:=Nat.mod_lt idx (by omega)
  simp only [List.getD,List.getElem?_map,List.getElem?_range hidxMN,Option.map_some,Option.getD_some]
  rw [hsum_fold _ hdivM _ hmodN,show idx/N*N+idx % N = idx by rw [Nat.mul_comm,Nat.div_add_mod]]
  have hrew_w:(∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
      if (res.getD ZW 0*res.getD Zr 0) % q = res.getD idx 0 then xs.getD ZW 0*ys.getD Zr 0 else 0) =
      ∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
        if (res.getD ZW 0*res.getD Zr 0) % q = res.getD idx 0 then
          word (2^W) La (zi q B idxA (res.getD ZW 0)) *
          word (2^W) Lb (zi q B idxB (res.getD Zr 0))
        else 0:=by
    refine Finset.sum_congr rfl fun ZW h1 =>Finset.sum_congr rfl fun Zr h2 =>?_
    split_ifs
    · rw [hx.2 ZW (Finset.mem_range.mp h1),hy.2 Zr (Finset.mem_range.mp h2)]
    · rfl
  rw [hrew_w]
  have hcp:=(YZ hvu).2.1 idx zE
  exact zk6 hq hLa hLb KV hvu hcp.1 hcp.2
noncomputable def zef {q s ka kb La Lb S:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ} {res xs ys:List ℕ}
    (KT:∀ a i,i < La → zi q B idxA a i < 2^zV s)
    (KU:∀ a i,i < Lb → zi q B idxB a i < 2^zV s)
    (hS:La+Lb+1 ≤ S)
    (hres_lt:res.length < 2^zV s)
    (hvu:Qb q res = true)
    (hx:zS q s idxA La res xs) (hy:zS q s idxB Lb res ys)
    (c:ℕ) :
    (∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
      if (res.getD ZW 0*res.getD Zr 0) % q = c then xs.getD ZW 0*ys.getD Zr 0 else 0) <
    2^(S*zV s):=by
  set Pset:=(range res.length ×ˢ range res.length).filter
    (fun p =>(res.getD p.1 0*res.getD p.2 0) % q = c)
  have hsum_eq:(∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
      if (res.getD ZW 0*res.getD Zr 0) % q = c then xs.getD ZW 0*ys.getD Zr 0 else 0) =
      ∑ p ∈ Pset,word (2^zV s) La (zi q B idxA (res.getD p.1 0)) *
                  word (2^zV s) Lb (zi q B idxB (res.getD p.2 0)):=by
    rw [Finset.sum_filter,Finset.sum_product]
    refine Finset.sum_congr rfl fun ZW h1 =>Finset.sum_congr rfl fun Zr h2 =>?_
    split_ifs
    · rw [hx.2 ZW (Finset.mem_range.mp h1),hy.2 Zr (Finset.mem_range.mp h2)]
    · rfl
  have hcard_le:Pset.card ≤ res.length:=by
    have hinj:∀ p ∈ Pset,∀ p' ∈ Pset,p.1 = p'.1 → p = p':=by
      intro p hp p' hp' h1
      simp only [Pset,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp hp'
      have hq1:=(YZ hvu).2.1 p.1 hp.1.1
      have hq2:=(YZ hvu).2.1 p.2 hp.1.2
      have hq2':=(YZ hvu).2.1 p'.2 hp'.1.2
      have hcong:res.getD p.1 0*res.getD p.2 0 ≡ res.getD p.1 0*res.getD p'.2 0 [MOD q]:=by
        change (res.getD p.1 0*res.getD p.2 0) % q = (res.getD p.1 0*res.getD p'.2 0) % q
        rw [hp.2,h1,hp'.2]
      have hcancel:=Nat.ModEq.cancel_left_of_coprime hq1.2.symm hcong
      have heq_val:res.getD p.2 0 = res.getD p'.2 0:=by
        change res.getD p.2 0 % q = res.getD p'.2 0 % q at hcancel
        rwa [Nat.mod_eq_of_lt hq2.1,Nat.mod_eq_of_lt hq2'.1] at hcancel
      have hnd:=(YZ hvu).1
      simp only [List.getD,List.getElem?_eq_getElem hp.1.2,List.getElem?_eq_getElem hp'.1.2,Option.getD_some,
        List.Nodup.getElem_inj_iff hnd] at heq_val
      exact Prod.ext h1 heq_val
    have Qm:Pset.image Prod.fst ⊆ range res.length:=by
      intro a ha; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card Qm).trans (by simp)
  rw [hsum_eq]
  exact zd8 KT KU hS Pset
    (hcard_le.trans_lt hres_lt) _ _

end OuterKronecker

end B6f45

end
