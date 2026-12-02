import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129031__k12
open PEqualNP.CircuitLowerBounds
abbrev aK:=BitVec 64
abbrev aT:=Fin 64
def zero:aK:=0
def dn:aK:=BitVec.allOnes 64
def gn (a:aK):aK := ~~~a
def bA (d:Nat) (a b:aK):aK :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aJ (a:aK):Prop:=a ≠ zero ∧ a ≠ dn
def aL (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dt (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aM {u d} (h:aL u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem fF {u d} (h:aL u d) (a b:aK):bA d a b = bA (dt d) b a:=by
  rcases aM h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bA,dt,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem im {u d} (h:aL u d):aL u (dt d) ∧ dt (dt d) = d:=by
  rcases aM h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (aD:aK):Nat → Finset aK → Prop
  | 0,S=>S = {aD} ∧ aJ aD
  | k + 1,S => ∃ (U:Finset aK) (a b:aK) (d:Nat),aL u d ∧ S = insert a (insert b U) ∧
      aJ a ∧ aJ b ∧ a ≠ b ∧
      bA d a b ∉ insert a (insert b U) ∧ Live u aD k (insert (bA d a b) U)
theorem Live.stop {u} {aD:aK} (hp:aJ aD):Live u aD 0 {aD}:=⟨rfl,hp⟩
theorem Live.binary {u} {aD:aK} {k:Nat} {U:Finset aK} {a b:aK} {d:Nat} (hd:aL u d)
    (ha:aJ a) (hb:aJ b) (hab:a ≠ b)
    (hfresh:bA d a b ∉ insert a (insert b U)) (tail:Live u aD k (insert (bA d a b) U)) :
    Live u aD (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {aD:aK} {bf : ∀ (k:Nat) (S:Finset aK),Live u aD k S → Prop}
    (stop : ∀ (hp:aJ aD),bf 0 {aD} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aK} {a b:aK} {d:Nat} (hd:aL u d)
      (ha:aJ a) (hb:aJ b) (hab:a ≠ b)
      (hfresh:bA d a b ∉ insert a (insert b U)) (tail:Live u aD k (insert (bA d a b) U)),
      bf k (insert (bA d a b) U) tail →
      bf (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aK} (h:Live u aD k S):bf k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dB {u aD k S} (h:Live u aD k S) : ∀ a ∈ S,aJ a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma it {u aD k S} (h:Live u aD k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bA d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aT) (a:aK):Bool:=a.getLsbD i.val
private lemma ba (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bo (i):bit i dn = true:=by simp only [bit,dn,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma co (i) (a:aK):bit i (gn a) = !(bit i a):=by simp only [bit,gn,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bY (i d) (a b:aK):bit i (bA d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bA
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aY {a b:aK} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cu (u:Bool) (a:aK):aK:=if u && bit 0 a then gn a else a
theorem iz (a:aK):cu false a = a:=rfl
theorem lm (a:aK):bit 0 (cu true a) = false:=by
  cases h:bit 0 a <;> simp only [cu,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,co,Bool.not_true]
theorem gE {u} {a:aK} (h:bit 0 a = false):cu u a = a:=by simp only [cu,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem kq (a:aK):gn (gn a) = a:=by simp only [gn,BitVec.not_not]
theorem ia (a:aK):cu true (gn a) = cu true a:=by
  cases h:bit 0 a <;> simp only [cu,co,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,kq]
theorem gG {a:aK} (h:aJ (gn a)):aJ a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem gH {u} {a:aK} (h:aJ (cu u a)):aJ a:=by
  unfold cu at h
  split at h
  · exact gG h
  · exact h
def bU (d:Bool) (a b:aK):=if d then a ||| b else a &&& b
theorem bQ (i) (d:Bool) (a b:aK):bit i (bU d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bU,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bU,bit,ite_true,BitVec.getLsbD_or]]
theorem iA (d:Bool) (a b:aK) :
    ∃ e,e < 4 ∧ cu true (bU d a b) = bA e (cu true a) (cu true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aY
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cu,bQ,ha,hb,bY,co,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aK) (g:Gate):aK :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bU false) dn
  | .or=>xs.foldr (bU true) zero
  | .not=>gn (xs.headD zero)
  | _=>zero
def bN:List Gate → List aK → List aK
  | [],w=>w
  | g :: gs,w=>bN gs (w ++ [gv w g])
def aS (w:List aK) (v:aK):Prop:=v ∈ w ∨ ¬aJ v
def cK (u:Bool) (w:List aK) (v:aK):Prop:=aS w (cu u v)
private lemma fG (a:aK) :
    bA 0 a dn = a ∧ bA 1 a zero = a ∧
    bA 0 a zero = zero ∧ bA 1 a dn = dn ∧
    bA 0 a a = a ∧ bA 1 a a = a ∧ bA 2 a a = zero ∧ bA 3 a a = zero ∧ bA 2 a zero = a ∧
    bA 3 zero a = a ∧ bA 2 zero a = zero ∧ bA 3 a zero = zero ∧ bA 0 zero a = zero ∧ bA 1 zero a = a ∧
    bA 0 dn a = a ∧ bA 1 dn a = dn:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aY <;> intro i <;>
    simp only [bY,ba,bo,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma kp:gn zero = dn ∧ gn dn = zero:=by decide
private lemma cS {w:List aK} {a:aK} (h:aS w a) :
    a = zero ∨ a = dn ∨ a ∈ w ∧ aJ a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dn
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cJ (u:Bool) (w:List aK) (z:aK):Prop :=
  ∃ d a b,aL u d ∧ a ∈ w ∧ b ∈ w ∧ aJ a ∧ aJ b ∧ a ≠ b ∧ z = bA d a b
private lemma gN {u w a b} (d:Nat) (hd:aL u d) (ha:aS w a) (hb:aS w b)
    (no:u = true → a ≠ dn ∧ b ≠ dn) :
    aS w (bA d a b) ∨ cJ u w (bA d a b):=by
  have rz:aS w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aS w dn:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=fG a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=fG b
  by_cases he:a = b
  · subst b
    left
    rcases aM hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cS ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases aM hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aM hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases cS hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases aM hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aM hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem dP (a:aK):cu true a ≠ dn:=by
  intro h
  have:=lm a
  rw [h,bo] at this
  exact Bool.noConfusion this
theorem eT {u w a b} (d:Bool) (ha:cK u w a) (hb:cK u w b) :
    cK u w (bU d a b) ∨ cJ u w (cu u (bU d a b)):=by
  cases u
  · have e:bU d a b = bA (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=gN (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cK
    simp only [iz] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=iA d a b
    unfold cK
    rw [eq]
    exact gN e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dP a,dP b⟩)
theorem bV {u w} {v:aK} (h:v = zero ∨ v = dn):cK u w v:=by
  refine Or.inr fun hp => ?_
  have:=gH hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma c8 {u} (w:List aK) (i:Nat):cK u (w.map (cu u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bV (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem ku {w a} (h:cK true w a):cK true w (gn a):=by
  unfold cK
  rwa [ia]
def aV (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma iL (u:Bool) (w:List aK) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aV g = false) :
    cK u (w.map (cu u)) (gv w g) ∨ (aV g = false ∧ cJ u (w.map (cu u)) (cu u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cK u (w.map (cu u)) ((l.map (fun i=>w.getD i zero)).foldr (bU d) (if d then zero else dn)) ∨
      cJ u (w.map (cu u)) (cu u ((l.map (fun i=>w.getD i zero)).foldr (bU d) (if d then zero else dn))):=by
    have unit (v:aK):bU d v (if d then zero else dn) = v:=by
      apply aY
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bQ,bo,Bool.and_true];simp only [ite_true,bQ,ba,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bV (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (c8 w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact eT d (c8 w i) (c8 w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bV (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,kp]))
    | cons i l=>exact ku (c8 w i)
private lemma eU {u aD} {w:List aK} {z:aK} {k S c} (h:Live u aD k S)
    (hz:aS w z ∨ (c = 1 ∧ cJ u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aD k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dB h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bA d a b)
        have ht:Live u aD k (insert (bA d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bA d a b ∉ insert a (insert b U):=by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,fun v hv=>by rcases Finset.mem_insert.mp hv with rfl | hv;exact ha;rcases Finset.mem_insert.mp hv with rfl | hv;exact hb;exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn:a ≠ z:=fun hh=>hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h=>hn (List.mem_singleton.mp h))
private lemma kA {u aD} (gs:List Gate) (w:List aK)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aV g = false)
    (hp:aJ aD) (hout:aD ∈ (bN gs w).map (cu u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aV g) ∧ Live u aD k S ∧ ∀ a ∈ S,a ∈ w.map (cu u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aD},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=iL u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aS (w.map (cu u)) (cu u (gv w g)) ∨
        ((if aV g then 0 else 1) = 1 ∧ cJ u (w.map (cu u)) (cu u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=eU ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aV g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma iG (i) (w:List aK) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (ba _).symm
  | some a=>rfl
private lemma lr (i) (g:Gate) (w:List aK)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,iG]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bo _
    | cons a l ih =>
      change bit i (bU false _ _) = (_ && _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact ba _
    | cons a l ih =>
      change bit i (bU true _ _) = (_ || _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (gn zero) = !false
      rw [co,ba]
    | cons a l=>exact co _ _
private lemma fe (gs:List Gate) (i) (w:List aK)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bN gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bN gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,lr i g w (hg g (List.mem_cons_self ..))]
abbrev aA (R:Type):=R → Bool
def fE {R} (a:aA R):aA R:=fun r => !(a r)
def aH {R} (isOr:Bool) (a b:aA R):aA R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def ds {R} (d:Nat) (a b:aA R):aA R :=
  if d = 0 then aH false a b else if d = 1 then aH true a b else
    if d = 2 then aH false a (fE b) else aH false (fE a) b
def ao {R} (a:aA R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bM {R} (a:aA R):Nat:=by
  classical exact if ao a then 1 else 0
noncomputable def dW {R} (xs:List (aA R)):Nat:=(xs.map bM).sum
def H {R} (u:Bool) (lq:List (aA R)) (v:aA R):Prop :=
  v ∈ lq ∨ ao v ∨ (u = true ∧ fE v ∈ lq)
def em {R} (u:Bool) (lq xs:List (aA R)) := ∀ a ∈ xs,H u lq a
def Reach {R} (u:Bool) (ah:List (aA R)):Nat → List (aA R) → Prop
  | 0,b=>b = ah
  | p + 1,c => ∃ (op:Bool) (ae:List (aA R)) (a b:aA R),Reach u ah p ae ∧ H u ae a ∧
      H u ae b ∧ c = aH op a b :: ae
theorem Reach.start {R u} {ah:List (aA R)}:Reach u ah 0 ah:=rfl
theorem Reach.two {R u} {ah:List (aA R)} {p ae a b} (op:Bool) (h:Reach u ah p ae)
    (ha:H u ae a) (hb:H u ae b):Reach u ah (p + 1) (aH op a b :: ae) :=
  ⟨op,ae,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ah:List (aA R)} {bf : ∀ p ae,Reach u ah p ae → Prop}
    (start:bf 0 ah Reach.start)
    (two : ∀ {p ae a b} (op:Bool) (h:Reach u ah p ae) (ha:H u ae a)
      (hb:H u ae b),bf p ae h →
      bf (p + 1) (aH op a b :: ae) (Reach.two op h ha hb))
    {p ae} (h:Reach u ah p ae):bf p ae h:=by
  induction p generalizing ae with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,ae,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aI {α:Type} (s8:Bool) (x:α) (xs:List α):=if s8 then x :: xs else xs
def Run {R} (u:Bool) (bx:aA R):Nat → List (aA R) → Prop
  | 0,zs=>List.Perm [bx] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:aA R) (aj:List (aA R)),aL u op ∧ (a :: b :: aj).Perm zs ∧
      Run u bx s (ds op a b :: aI ka a (aI kb b aj))
theorem Run.stop {R u} {bx:aA R}:Run u bx 0 [bx]:=List.Perm.refl _
theorem Run.perm {R u} {bx:aA R} {s:Nat} {xs zs:List (aA R)} (p:xs.Perm zs)
    (h:Run u bx s xs):Run u bx s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,aj,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,aj,hd,q.trans p,h⟩
theorem Run.two {R u} {bx:aA R} {s:Nat} {a b:aA R} {aj:List (aA R)} (op:Nat) (hd:aL u op) (ka kb:Bool)
    (h:Run u bx s (ds op a b :: aI ka a (aI kb b aj))):Run u bx (s + 1) (a :: b :: aj) :=
  ⟨op,ka,kb,a,b,aj,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bx:aA R} {bf : ∀ s ws,Run u bx s ws → Prop}
    (stop:bf 0 [bx] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bx s xs),bf s xs h → bf s zs (Run.perm p h))
    (two : ∀ {s a b aj} (op:Nat) (hd:aL u op) (ka kb:Bool) (h:Run u bx s (ds op a b :: aI ka a (aI kb b aj))),
      bf s _ h → bf (s + 1) (a :: b :: aj) (Run.two op hd ka kb h))
    {s ws} (h:Run u bx s ws):bf s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,aj,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem ck {R} (a:aA R) (xs):dW (a :: xs) = bM a + dW xs:=by simp only [dW,List.map_cons,List.sum_cons]
theorem ez {R} (a:aA R) (xs) (k:Bool):dW xs ≤ dW (aI k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bO {R} {a:aA R} (h:ao a):ao (fE a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ci {R} (a:aA R):fE (fE a) = a:=by funext r;simp only [fE,Bool.not_not]
theorem fH {R} (a:aA R):bM (fE a) = bM a:=by
  have:ao (fE a) ↔ ao a:=⟨fun h=>ci a ▸ bO h,bO⟩
  by_cases h:ao a
  · simp only [bM,h,this.mpr h,ite_true]
  · simp only [bM,h,show ¬ao (fE a) from fun x=>h (this.mp x),ite_false]
theorem bz {R u} {ae:List (aA R)} {a} (hu:u = true) (h:H u ae a):H u ae (fE a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ci a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bO h))
  · exact Or.inl h
theorem ep {R} {a b:aA R} (op) (h:ao a) (g:ao b):ao (aH op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem es {R u} (op) {a b:aA R} {ae}
    (h:ao a ∨ ao b) (ha:H u ae a) (hb:H u ae b):H u ae (aH op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aH,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [aH,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [aH,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aH,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aH,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [aH,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [aH,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aH,ite_true,Bool.or_true]⟩)
theorem bk {R u} {ae v} (w:aA R) (h:H u ae v):H u (w :: ae) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem gp {R u} (ah:List (aA R)) {p ae a b} (op) (hp:Reach u ah p ae)
    (ha:H u ae a) (hb:H u ae b) :
    ∃ q az,Reach u ah q az ∧ H u az (aH op a b) ∧
      (∀ v,H u ae v → H u az v) ∧ q + bM a + bM b ≤ p + 1 + bM (aH op a b):=by
  classical
  by_cases c:ao a ∨ ao b
  · refine ⟨p,ae,hp,es op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ao a <;> by_cases cb:ao b
    · simp only [bM,ca,cb,ep op ca cb,ite_true];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ao a:=fun h=>c (Or.inl h)
    have cb : ¬ao b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bk _ h,?_⟩
    simp only [bM,ca,cb,ite_false];omega
theorem d3 {R u} {ae:List (aA R)} {d a b} (hd:aL u d) (ha:H u ae a) (hb:H u ae b) :
    ∃ op x y,ds d a b = aH op x y ∧ H u ae x ∧ H u ae y ∧ bM x = bM a ∧ bM y = bM b:=by
  rcases aM hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,fE b,rfl,ha,bz hu hb,rfl,fH b⟩
  · exact ⟨false,fE a,b,rfl,bz hu ha,hb,fH a,rfl⟩
theorem fI {R u} (ah:List (aA R)) {p ae a b} (d) (hd:aL u d) (hp:Reach u ah p ae)
    (ha:H u ae a) (hb:H u ae b) :
    ∃ q az,Reach u ah q az ∧ H u az (ds d a b) ∧
      (∀ v,H u ae v → H u az v) ∧ q + bM a + bM b ≤ p + 1 + bM (ds d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=d3 hd ha hb
  rw [e,← cx,← cy]
  exact gp ah op hp hx hy
theorem db {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aI k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dz {R u} {bx:aA R} (nc : ¬ao bx) {s ws}
    (h:Run u bx s ws) (ah:List (aA R)) {p ae}
    (hp:Reach u ah p ae) (hs:em u ae ws) :
    ∃ q az,Reach u ah q az ∧ H u az bx ∧ q + dW ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p ae with
  | stop=>exact ⟨p,ae,hp,hs _ (List.mem_cons_self ..),by simp only [dW,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bM,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have iM:em u ae _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp iM
    exact ⟨q,W,hW,hv,by simpa only [dW,← (eq.map bM).sum_eq] using hl⟩
  | @two s a b aj op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=fI ah op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:em u T (ds op a b :: aI ka a (aI kb b aj)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases db hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (db hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dU:=ez a (aI kb b aj) ka
    have hlen' := ez b aj kb
    rw [ck] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [ck,ck]
    omega
def ag (a:aK):aA aT:=fun r=>bit r a
def bL (f:aA aT):aK:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bi (f:aA aT) (r:aT):bit r (bL f) = f r:=by
  simp only [bit,bL,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem ch (v:aK):bL (ag v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bi (ag v) ⟨j,hj⟩
theorem et (f:aA aT):ag (bL f) = f:=by funext r;exact bi f r
theorem ln (a:aK):ag (gn a) = fE (ag a):=by funext r;exact co _ _
theorem ib (d:Nat) (a b:aK):ag (bA d a b) = ds d (ag a) (ag b):=by
  funext r;simp only [ag,bY,ds];split_ifs <;> rfl
theorem fM {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aI d a l).map f = aI d (f a) (l.map f):=by cases d <;> rfl
theorem cF {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aI k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem c9 (k:Bool) (a:aK) (l:List aK) :
    (aI k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma bZ (a b:aK) (U:Finset aK) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U:=by
  ext j
  by_cases aa:a ∈ U <;> by_cases bb:b ∈ U
  · simp only [decide_eq_true aa,decide_eq_true bb,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2)),
           fun hj=>if ha:j = a then Or.inl ha else if hb:j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb,ha,hj⟩)⟩
  · simp only [decide_eq_true aa,decide_eq_false bb,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.2.2),
           fun hj=>if ha:j = a then Or.inl ha else Or.inr ⟨fun hb=>bb (hb ▸ hj),ha,hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_true bb,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2),
           fun hj=>if hb:j = b then Or.inl hb else Or.inr ⟨hb,fun ha=>aa (ha ▸ hj),hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_false bb,Bool.false_eq_true,ite_false,Finset.mem_erase]
    exact ⟨fun ⟨_,_,hj⟩=>hj,fun hj=>⟨fun hb=>bb (hb ▸ hj),fun ha=>aa (ha ▸ hj),hj⟩⟩
theorem fK {u} {T:aK} {k S} (h:Live u T k S) (v:List aK)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (ag T) k (v.map ag):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let aj:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aI kb b aj
    let tail:=aI ka a mid
    have er:aj.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ aj:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ aj:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:aj.Nodup:=Finset.nodup_toList _
    have bm:=cF kb b aj hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aI];rw [h];exact ar
      · dsimp only [mid,aI];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cF ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aI ka a (aI kb b aj)).toFinset = U
      rw [c9,c9,er]
      exact bZ a b U
    have hf:bA d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bA d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bA d a b :: aI ka a (aI kb b aj)).map ag) at progress
    rw [List.map_cons,fM,fM,ib] at progress
    have perm:(a :: b :: aj).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem iC (f:aA aT):bL (fE f) = gn (bL f):=by
  rw [← ch (gn (bL f)),ln,et]
theorem gk (d:Bool) (f g:aA aT):bL (aH d f g) = bU d (bL f) (bL g):=by
  apply aY;intro r;rw [bi,bQ,bi,bi];cases d <;> rfl
theorem ce {u} {ae:List (aA aT)} {a} (h:H u ae a) :
    cK u ((ae.map bL).map (cu u)) (bL a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bV
    cases b
    · exact Or.inl (aY fun i=>(bi _ i).trans (ba i).symm)
    · exact Or.inr (aY fun i=>(bi _ i).trans (bo i).symm)
  · have:=iC a
    refine Or.inl ?_
    rw [← ia,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem ek {u} {ah:List (aA aT)} {p ae}
    (h:Reach u ah p ae) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (ae.map bL).map (cu u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ah.map bL).map (cu u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p ae a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,gk] at sub
    have rep:=eT d (ce ha) (ce hb)
    obtain ⟨k',S',hk,run',sub'⟩:=eU (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aX (a:aK):Bool := !(bit 0 a)
theorem h9 {u} {w:List aK} (h:w.all aX = true):w.map (cu u) = w:=by
  have e:w.map (cu u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact gE (by have hw:=List.all_eq_true.mp h a ha;simp only [aX,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem gI {u} {ah:List aK} {p ae T} (hp:aJ T) (nT:aX T = true) (nR:ah.all aX = true)
    (h:Reach u (ah.map ag) p ae) (hit:H u ae (ag T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ah:=by
  have hm:=ce hit
  rw [ch] at hm
  unfold cK at hm
  rw [gE (by simp only [aX,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=ek h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ah.map ag).map bL = ah:=by simp only [List.map_map,Function.comp_def,ch,List.map_id']
  rw [e,h9 nR] at hs
  exact hs
theorem bK {u T k S} (h:Live u T k S) {r s:aT}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bY,bY,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem dl {u T k S} (h:Live u T k S) (ah:List aK) (a:aK)
    (sub : ∀ v ∈ S,v ∈ ah) (r s:aT) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ah,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bK h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cM {u T k S} (h:Live u T k S) (none:u = false) {r s:aT}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bY] at hp hn
      subst none
      rcases aM hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · simp only [ite_true,Bool.and_eq_true,Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a,Finset.mem_insert_self ..,hp.1,hn⟩
        · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp.2,hn⟩
      · simp only [Nat.reduceEqDiff,ite_false,ite_true,Bool.or_eq_true,Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a,Finset.mem_insert_self ..,hp,hn.1⟩
        · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp,hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def lA (u:Bool) (ah:List aK) (T:aK) (L:Nat):Prop :=
  ∀ p ae,Reach u (ah.map ag) p ae → H u ae (ag T) → L ≤ p
def ak (u:Bool) (T:aK) (cap:Nat) (S:Finset aK):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dp (T:aK) (ah:List aK) (a:aK):Prop :=
  ∃ r s:aT,bit r T ≠ bit s T ∧ ∀ v ∈ ah,v ≠ a → bit r v = bit s v
theorem du {u ah T L} (hp:aJ T) (nT:aX T = true) (nR:ah.all aX = true)
    (essential : ∀ a ∈ ah,dp T ah a)
    (noRun:ak u T L ah.toFinset):lA u ah T (L + 1):=by
  intro p ae h ha
  obtain ⟨k,S,hk,run,hs⟩:=gI hp nT nR h ha
  have he:ah.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact dl run ah a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bT {v:aK} (hv:aJ v) : ¬ao (ag v):=by
  rintro ⟨b,h⟩
  have hr:cK false [] v:=by
    apply bV
    cases b
    · exact Or.inl (aY fun i=>(congrFun h i).trans (ba i).symm)
    · exact Or.inr (aY fun i=>(congrFun h i).trans (bo i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aK:=BitVec.ofNat 64 a
def bB:Nat:=18446744073709551615
def fB (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem gM (w p:Nat):fB w p = w.testBit p:=by
  unfold fB
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def fC (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
def xN:Nat → Nat
  | 0=>12297829382473034410
  | 1=>14757395258967641292
  | 2=>17361641481138401520
  | 3=>18374966859414961920
  | 4=>18446462603027742720
  | _=>18446744069414584320
def nb (o a b:Nat):Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem aB (r:aT) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem aE (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bC (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cC (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem ll {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cd (w p:Nat):fC w (Nat.pow 2 p) = w.testBit p:=by
  unfold fC
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [aE,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [aE,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [ll hnz];rfl
theorem iE (o a b:Nat):W (nb o a b) = bA o (W a) (W b):=by
  apply aY;intro r;rw [bY,aB,aB,aB]
  by_cases h0:o = 0
  · subst h0;exact aE a b _
  by_cases h1:o = 1
  · subst h1;exact bC a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cC,aE];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [ll h0,ll h1,ll h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cC,aE];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem iH (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aL u e ∧ ∀ a b,bA o a b = bA e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bA,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem oA:W bB = dn:=by
  apply aY;intro r;rw [aB,bo];revert r;decide +kernel
theorem lB {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bg (R:List Nat):List aK:=R.map fun i=>W (xN i)
def ii (u:Bool) (R:List Nat) (T L:Nat):Prop:=lA u (bg R) (W T) L
def bn (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bg R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev pG (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aX (W T) = true ∧ (bg R).Nodup ∧ (bg R).all aX = true ∧
  (∀ a ∈ bg R,dp (W T) (bg R) a) ∧ aJ (W T)
theorem bP {T R E} (h:bn T R E = true):pG T R:=by
  simp only [bn,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bg R,dp (W T) (bg R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [aB,aB];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [aB,aB]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(aB 0 T).trans h0;simp only [aX,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(aB 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aX,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,ba,ba] at hd;exact hd rfl
      · intro hh;rw [hh,bo,bo] at hd;exact hd rfl
theorem pK {u T R E K} (hB:bn T R E = true) (h:ak u (W T) K (bg R).toFinset) :
    ii u R T (K + 1):=by
  have b:=bP hB
  exact du b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem eY : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def bc (ws:List aK) (a b:aK) (d:Nat) (ka kb:Bool):List aK :=
  bA d a b :: aI ka a (aI kb b ((ws.erase a).erase b))
theorem ex {l:List aK} (h:l.Nodup) (a:aK):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem il {u} {T:aK} {cap:Nat} {ws:List aK} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aL u d → ∀ ka kb,a ≠ b → bA d a b ∉ ws →
      aJ (bA d a b) → (bc ws a b d ka kb).length ≤ cap →
      ak u T (cap - 1) (bc ws a b d ka kb).toFinset) :
    ak u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bA d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dB tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let aj:=(ws.erase a).erase b
    have er:aj.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show aj = (ws.erase a).erase b by rfl,ex (hn.erase _) b,ex hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aI ka a (aI kb b aj)).toFinset = U:=by
      rw [c9,c9,er,he,her]
      exact bZ a b U
    have rn:aj.Nodup:=(hn.erase _).erase _
    have ar:a ∉ aj:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ aj:=(hn.erase a).not_mem_erase
    have nk:=cF kb b aj rn br
    have ax:a ∉ aI kb b aj:=by cases hkb:kb;exact ar;simp only [aI,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(bc ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cF ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(bc ws a b d ka kb).toFinset = insert (bA d a b) U:=by
      change (bA d a b :: aI ka a (aI kb b aj)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=it tail
    have len:(bc ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def fw (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bE (aj:List Nat) (a b z:Nat) (ka kb:Bool):List aK:=W z :: aI ka (W a) (aI kb (W b) (aj.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def be (aj:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: aj else aj) else bif kb then b :: aj else aj)
theorem d5 (aj:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((be aj a b z ka kb).map W).toFinset = (bE aj a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [be,bE,aI,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem gu (aj:List Nat) (a b z:Nat) (ka kb:Bool) :
    (be aj a b z ka kb).length = (bE aj a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [be,bE,aI,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem gw {aj:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ be aj a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ aj:=by
  cases ka <;> cases kb <;> simp only [be,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem ir {aj:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bE aj a b z ka kb).Nodup) :
    ((be aj a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((be aj a b z ka kb).map W).toFinset.card = (bE aj a b z ka kb).length:=by
    rw [d5,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,gu]
def sq:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>sq xs n
theorem fv : ∀ {l:List α} {n:Nat} {x:α},sq l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (fv h)
def oB:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && oB (y :: l)
theorem iF {l:List Nat} (h:oB l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [oB,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [oB,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem ij {l:List Nat} (h:oB l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=iF h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>lB (h2 x hx) (h2 y hy) e⟩
def dq (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ak u (W T) k (s.map W).toFinset
theorem go (u T k):dq u T k []:=fun _ h=>by cases h
private lemma bj {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dn) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bB || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bB || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact oA))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem X {u R T E K W'} (hB:bn T R E = true) (hI:dq u T K W')
    (h:W'.contains (R.map xN) = true):ii u R T (K + 1):=by
  apply pK hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bg,List.map_map,Function.comp_def] using this
def af {R S:Type} (rows:S → R) (a:aA R):aA S:=fun r=>a (rows r)
theorem ew {R S:Type} (rows:S → R) (k:Bool) (a:aA R) (ws) :
    (aI k a ws).map (af rows) = aI k (af rows a) (ws.map (af rows)):=by cases k <;> rfl
theorem cT {R S:Type} (rows:S → R) (d) (a b:aA R) :
    af rows (ds d a b) = ds d (af rows a) (af rows b):=by unfold ds;split_ifs <;> rfl
theorem fx {R S:Type} {u} (rows:S → R) {bx s ws} (h:Run u bx s ws) :
    Run u (af rows bx) s (ws.map (af rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,ew,cT] at ih ⊢;exact Run.two op hd ka kb ih
theorem dX {R S:Type} {u} (rows:S → R) {bx s ws} (h:Run u bx s ws)
    (nc : ¬ao (af rows bx)) {ah:List (aA S)} {p ae L}
    (hp:Reach u ah p ae) (hs:em u ae (ws.map (af rows)))
    (hl : ∀ q bs,Reach u ah q bs → H u bs (af rows bx) → L ≤ q) :
    L + dW (ws.map (af rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dz nc (fx rows h) ah hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev ab:=Nat × Nat × List Nat × Bool
def cD (u:Bool) (R:List Nat) (T:Nat) (s:ab):Prop :=
  (∃ (f:aT → aT) (ah:List aK),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bg R,H u (ah.map ag) (af f (ag a))) ∧
    ¬ao (af f (ag (W T))) ∧
    ∀ p ae,Reach u (ah.map ag) p ae → H u ae (af f (ag (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def gi (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (gi d l)
def gx (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>gx u (bif fw u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fJ (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aT → aT) (v:Nat):aA aT:=af f (ag (W v))
def PS (u:Bool) (f:aT → aT) (ae:List (aA aT)) (P:List Nat):Prop := ∀ v ∈ P,H u ae (RF f v)
theorem cB (f:aT → aT) (v:Nat) (r:aT):RF f v r = v.testBit (f r).val:=aB _ _
theorem d0 {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [aB] at h;rw [cB,cB]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem fy {f:aT → aT}:RF f 0 = fun _=>false:=by funext r;rw [cB];exact Nat.zero_testBit _
theorem kv {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem gL {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = fE (RF f m):=by
  funext r;have h:=dom r;rw [aB] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cB,cB]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem iJ {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bM (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ao (RF f v):=by
      rw [← d0 dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,fy];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,kv dom];exact ⟨true,rfl⟩
    simp only [bM,c,↓reduceIte];exact Nat.le_refl 1
theorem pH {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ae P v} (hP:PS u f ae P)
    (h:av u d P v = true):H u ae (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← d0 dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,fy];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,kv dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,gL dom] at e
    have e' := bz hu e;rwa [ci] at e'
theorem ks {u} {f:aT → aT} {ah ae p P} (o a b:Nat) (ho:fw u o = true) (hr:Reach u ah p ae) (hP:PS u f ae P)
    (ha:H u ae (RF f a)) (hb:H u ae (RF f b)) :
    ∃ az,Reach u ah (p + 1) az ∧ PS u f az P ∧ H u az (RF f (nb o a b)) ∧ ∀ v,H u ae v → H u az v:=by
  obtain ⟨e,he,heq⟩:=iH u o ho
  have hn:RF f (nb o a b) = ds e (RF f a) (RF f b):=by unfold RF;rw [iE,heq,ib,cT]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=d3 (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bk _ (hP v hv),?_,fun v hv=>bk _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem gO {u} {f:aT → aT} {ae P} (hP:PS u f ae P) (i:Nat):H u ae (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,fy⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem iu {u} {f:aT → aT} {ah} (cs:List (Nat × Nat × Nat)) {ae p P} (hr:Reach u ah p ae)
    (hP:PS u f ae P) : ∃ az,Reach u ah (p + cs.length) az ∧ PS u f az (gx u P cs):=by
  induction cs generalizing ae p P with
  | nil=>exact ⟨ae,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ az,Reach u ah (p + 1) az ∧ PS u f az (bif fw u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:fw u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bk _ (hP v hv)⟩
      · obtain ⟨az,h1,h2,h3,_⟩:=ks c.1 _ _ ho hr hP (gO hP c.2.1) (gO hP c.2.2)
        refine ⟨az,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨az,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bR:=Nat × Nat × Nat × List Nat
def cE (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cE u d m)
def cp (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cp u d P vs (Nat.add acc 1)
    else if avD u d P m then cp u d P vs acc
    else none
def dA (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def fc (u:Bool) (k:Nat) (aj:List Nat) (a b z:Nat) (ka kb:Bool) (c:bR):Bool :=
  match cp u c.1 c.2.2.2 aj 0 with
  | none=>false
  | some s0 =>
    let ma:=Nat.land a c.1
    let ca:=Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb:=Nat.land b c.1
    let cb:=Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz:=Nat.land z c.1
    let cz:=Nat.beq mz 0 || Nat.beq mz c.1
    let sum:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem cV {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ae P} (hP:PS u f ae P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    H u ae (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact pH dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cE u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← d0 dom v]
    unfold cE at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [gL dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bz hn.1 got
      rwa [ci] at out
    · exact got
theorem cW {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ae P} (hP:PS u f ae P) :
    ∀ (l:List Nat) (acc s0:Nat),cp u d P l acc = some s0 →
      (∀ v ∈ l,H u ae (RF f v)) ∧ acc + gi d l = s0
  | [],acc,s0,h=>by
    simp only [cp,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [gi,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cp at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cW dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cV dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (gi d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cW dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cV dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (gi d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem lw {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    gi d l ≤ dW (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ck];exact Nat.add_le_add (iJ dom v) ih
theorem ey {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (aA aT)) :
    dA d ka a + dW l ≤ dW (aI ka (RF f a) l):=by
  cases ka
  · simp only [dA,aI,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (iJ dom a) _
theorem gQ (f:aT → aT) (aj:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bE aj a b z ka kb).map ag).map (af f) =
      RF f z :: aI ka (RF f a) (aI kb (RF f b) (aj.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bE,aI,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def ky (u:Bool) (_R:List Nat) (T:Nat) (c:bR):Prop :=
  ∃ (f:aT → aT) (ah:List aK) (ae:List (aA aT)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ao (af f (ag (W T))) ∧ Reach u (ah.map ag) c.2.2.1 ae ∧ PS u f ae c.2.2.2 ∧
    ∀ p ae,Reach u (ah.map ag) p ae → H u ae (af f (ag (W T))) → c.2.1 ≤ p
theorem ik {u R T c k aj a b o ka kb} (hc:ky u R T c) (ho:fw u o = true)
    (nd:(bE aj a b (nb o a b) ka kb).Nodup)
    (h:fc u k aj a b (nb o a b) ka kb c = true) :
    ak u (W T) k (bE aj a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ah,ae,dom,nc,hr,hP,lo⟩:=hc
  unfold fc at h
  cases hr0:cp u c.1 c.2.2.2 aj 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cW dom hP aj 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma:=Nat.land a c.1
    set ca:=Nat.beq ma 0 || Nat.beq ma c.1
    set mb:=Nat.land b c.1
    set cb:=Nat.beq mb 0 || Nat.beq mb c.1
    set mz:=Nat.land (nb o a b) c.1
    set cz:=Nat.beq mz 0 || Nat.beq mz c.1
    have hka:ka = true → (ca || avD u c.1 c.2.2.2 ma) = true:=by
      intro hkt;subst hkt;simp only [Bool.true_and] at h
      cases hx:(ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h;exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka;rfl;simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hkb:kb = true → (cb || avD u c.1 c.2.2.2 mb) = true:=by
      intro hkt;subst hkt;simp only [Bool.true_and] at h
      cases hx:(cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h;exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb;rfl;simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hsum:s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (gi c.1 aj + cn c.1 (nb o a b)) + (dA c.1 ka a + dA c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dA c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dA c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ah.map ag) q bank' ∧ PS u f bank' c.2.2.2 ∧ H u bank' (RF f (nb o a b)) ∧
        (∀ v,H u ae v → H u bank' v) ∧
        k + q < c.2.1 + ((gi c.1 aj + cn c.1 (nb o a b)) + (dA c.1 ka a + dA c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨az,n1,n2,n3,n4⟩:=ks o a b ho hr hP (cV dom hP ha') (cV dom hP hb')
        refine ⟨_,az,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,ae,hr,hP,cV dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:em u bank' (((bE aj a b (nb o a b) ka kb).map ag).map (af f)):=by
      rw [gQ]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aI kb (RF f b) (aj.map (RF f)),H u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cV dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cV dom r2 (hka rfl)
        · exact kb' v hv
    have cZ:=dX f (fK run _ nd rfl) nc r1 supp lo
    rw [gQ,ck] at cZ
    have m1:=ey dom ka a (aI kb (RF f b) (aj.map (RF f)))
    have m2:=ey dom kb b (aj.map (RF f))
    have m3:=lw dom aj
    have m4:=iJ dom (nb o a b)
    omega
def aw (u:Bool) (Z:List ab) (c:Nat × List (Nat × Nat × Nat)):bR :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(gx u (fJ s.1 s.2.2.1) c.2).map (cE u s.1))
theorem fd {u d} {f:aT → aT} {ae P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f ae P):PS u f ae (P.map (cE u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cE
  dsimp only
  split
  · rename_i hn
    rw [gL dom]
    simp only [Bool.and_eq_true] at hn
    exact bz hn.1 (hP x hx)
  · exact hP x hx
theorem ad {u R T} {Z:List ab} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cD u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aw u Z),ky u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ah,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ah.map ag) (fJ (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [d0 dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨ae,b1,b2⟩:=iu q.2 (Reach.start (u:=u) (ah:=ah.map ag)) ps
  exact ⟨f,ah,ae,dom,nc,by simpa only [aw,Nat.zero_add] using b1,
    by simpa only [aw] using fd dom b2,lo⟩
def bu (f:aT → aT) (a:aK):=bL fun r=>bit (f r) a
theorem aZ (f:aT → aT) (a:aK) (r:aT):bit r (bu f a) = bit (f r) a:=bi _ _
theorem gJ (f:aT → aT) (d:Nat) (a b:aK):bu f (bA d a b) = bA d (bu f a) (bu f b):=by
  apply aY;intro r;simp only [aZ,bY]
theorem gK (f:aT → aT) (onto:Function.Surjective f):Function.Injective (bu f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aZ,aZ,hr] at he
  exact he
theorem dx (f:aT → aT):bu f zero = zero ∧ bu f dn = dn:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aZ f zero ⟨j,hj⟩).trans ((ba _).trans (ba ⟨j,hj⟩).symm)
  · exact (aZ f dn ⟨j,hj⟩).trans ((bo _).trans (bo ⟨j,hj⟩).symm)
theorem fL {u T k S} (h:Live u T k S) (f:aT → aT) (onto:Function.Surjective f) :
    Live u (bu f T) k (S.image (bu f)):=by
  have inj:=gK f onto
  obtain ⟨fz,fo⟩:=dx f
  have pp (v) (p:aJ v):aJ (bu f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bu f (bA d a b) ∉ (insert a (insert b U)).image (bu f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,gJ] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def kC:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def kD:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def pI:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dm:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cm (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (pI i)) (Nat.land v (kC i) <<< dm i)) (Nat.land v (kD i) >>> dm i)
def ie (i:Nat) (r:aT):aT :=
  if (kC i).testBit r.val then Fin.ofNat 64 (r.val + dm i) else
    if (kD i).testBit r.val then Fin.ofNat 64 (r.val - dm i) else r
def eX (i:Nat) (r:aT):Prop :=
  ((pI i).testBit r.val = true ∧ (ie i r).val = r.val ∧ (decide (dm i ≤ r.val) && (kC i).testBit (r.val - dm i)) = false ∧ (kD i).testBit (dm i + r.val) = false) ∨
  ((pI i).testBit r.val = false ∧ dm i ≤ r.val ∧ (ie i r).val = r.val - dm i ∧ (kC i).testBit (r.val - dm i) = true ∧ (kD i).testBit (dm i + r.val) = false) ∨
  ((pI i).testBit r.val = false ∧ (ie i r).val = dm i + r.val ∧ (decide (dm i ≤ r.val) && (kC i).testBit (r.val - dm i)) = false ∧ (kD i).testBit (dm i + r.val) = true)
theorem cX : ∀ (i:Fin 5) (r:aT),eX i.val r ∧ ie i.val (ie i.val r) = r:=by
  unfold eX;decide +kernel
theorem d1 (i:Nat) (hi:i < 5) (v:Nat):W (cm i v) = bu (ie i) (W v):=by
  apply aY;intro r;rw [aB,aZ,aB]
  have e:(cm i v).testBit r.val = (((v.testBit r.val && (pI i).testBit r.val) ||
      (decide (dm i ≤ r.val) && (v.testBit (r.val - dm i) && (kC i).testBit (r.val - dm i)))) ||
      (v.testBit (dm i + r.val) && (kD i).testBit (dm i + r.val))):=by
    have s1:((Nat.land v (kC i) <<< dm i).testBit r.val) =
        (decide (dm i ≤ r.val) && (Nat.land v (kC i)).testBit (r.val - dm i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (kC i))
    have s2:((Nat.land v (kD i) >>> dm i).testBit r.val) =
        (Nat.land v (kD i)).testBit (dm i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (kD i))
    unfold cm;rw [bC,bC,s1,s2,aE,aE,aE]
  rw [e]
  rcases (cX ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (ie i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dm i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (ie i r).val = r.val - dm i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (ie i r).val = dm i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dm i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bH (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cm i v) v
theorem eS : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bH l a) = W (bH l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cm i a) = W (cm i b):=eS l hl' h
    rw [d1 i hi a,d1 i hi b] at e
    apply aY;intro r
    have e' := congrArg (bit (ie i r)) e
    rw [aZ,aZ,(cX ⟨i,hi⟩ r).2] at e'
    exact e'
def gj (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bH l T) T
theorem gF {u T k} (l:List Nat) (hT:gj T l = true) (s:List Nat)
    (h:ak u (W T) k ((s.map (bH l)).map W).toFinset):ak u (W T) k (s.map W).toFinset:=by
  simp only [gj,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ak u (W (bH l T)) k ((s.map (bH l)).map W).toFinset),
      ak u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bH [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ak u (W (cm i T)) k ((s.map (cm i)).map W).toFinset:=by
        apply ih hl' (cm i T) (s.map (cm i))
        have e1:(s.map (cm i)).map (bH l) = s.map (bH (i :: l)):=by rw [List.map_map];rfl
        have e2:bH l (cm i T) = bH (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (ie i):=fun r=>⟨ie i r,(cX ⟨i,hi⟩ r).2⟩
      have r2:=fL run (ie i) onto
      rw [← d1 i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cm i)).map W).toFinset = (s.map W).toFinset.image (bu (ie i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,d1 i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev sv:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev iD:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bF (q:sv):iD :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def pJ (T:Nat) (q:sv):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  fB T q.1 && fB T q.2.2.2.1 && fB T q.2.2.2.2.2 &&
  !(fB T q.2.1) && !(fB T q.2.2.1) && !(fB T q.2.2.2.2.1)
theorem cL (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx:x = 0
    · subst hx;simp only [Nat.zero_add,Nat.zero_xor]
    · have h0:x.testBit 0 = false ∨ y.testBit 0 = false:=by
        have hb:=congrArg (fun t=>t.testBit 0) h
        simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv:(x &&& y) / 2 = (x / 2) &&& (y / 2):=by
        apply Nat.eq_of_testBit_eq;intro i
        simp only [Nat.testBit_div_two,Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv,h])
      have hdiv:(x ^^^ y) / 2 = x / 2 ^^^ y / 2:=by
        apply Nat.eq_of_testBit_eq;intro i
        simp only [Nat.testBit_div_two,Nat.testBit_xor]
      have hmod_x:x % 2 = 0 ∨ x % 2 = 1:=Nat.mod_two_eq_zero_or_one x
      have hmod_y:y % 2 = 0 ∨ y % 2 = 1:=Nat.mod_two_eq_zero_or_one y
      have hxm:(x ^^^ y) % 2 = (x + y) % 2:=by
        have hb:(x ^^^ y).testBit 0 = (x + y).testBit 0:=by
          rw [Nat.testBit_xor,Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1,h2]
          · rfl
          · rfl
          · rfl
          · exfalso;rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0;exact absurd h0 (by decide)
        simp only [Nat.testBit_zero,decide_eq_decide] at hb
        have:(x ^^^ y) % 2 < 2:=Nat.mod_lt _ (by decide)
        have:(x + y) % 2 < 2:=Nat.mod_lt _ (by decide)
        omega
      have hc:(x + y) / 2 = x / 2 + y / 2:=by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1:=Nat.div_add_mod (x ^^^ y) 2
      have hd2:=Nat.div_add_mod (x + y) 2
      omega
theorem d2 (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0:(a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=cL (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem cc {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bI (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=d2 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dR {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem e9 {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aE,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dS {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← e9 hv]
  rw [bI,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem bJ {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K,m.testBit idx = false:=by
  by_contra h
  have hm_eq:m = 2 ^ K - 1:=by
    apply Nat.eq_of_testBit_eq;intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt:idx < K
    · simp only [hlt,decide_true]
      cases hb:m.testBit idx
      · exact False.elim (h ⟨idx,hlt,hb⟩)
      · rfl
    · simp only [hlt,decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq,Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def aW (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aW N m) (Nat.pow 2 N))
theorem dc (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aW N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aW,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=dc N m x hx
    change x * (1 + aW N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aW N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aW N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aW N m * x * 2 ^ N < 2 ^ N + aW N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aW N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aW N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aW N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem dd (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (aW N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (aW N (m + 1)) = 2 ^ N * Nat.mul x (aW N m) + x:=by
      change x * (1 + aW N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (aW N m)]
      rw [Nat.mul_comm (aW N m) x,Nat.mul_comm (x * aW N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N):=by
        have h1:N ≤ Nat.succ i' * N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel]
      exact dd N m x hx i' j (by omega) hj
def bt (bX bd:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fC w m then bX else 0) (Nat.mul (bt bX bd w ms) bd)
theorem ge (N w:Nat) : ∀ P:List Nat,
    bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bt,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=ge N w ps
    simp only [List.map_cons,bt,List.length_cons,Nat.succ_mul,cd]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem gf (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bt,bC,cd]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft];simp only [show ¬(j ≥ N) by omega,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false,Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one];simp only [hj,decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false:=by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega
      rw [h1,Bool.false_or]
      change (bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have iM:i' * N + N + j - N = i' * N + j:=by omega
      rw [iM]
      exact gf N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def aC (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fC w m then 1 else 0) (Nat.mul (aC w ms) 2)
theorem cA (w:Nat) : ∀ Q:List Nat,aC w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,aC,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cA w qs
    simp only [List.map_cons,aC,List.length_cons,Nat.pow_succ,cd]
    change ((bif w.testBit q then 1 else 0) ||| (aC w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dQ (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (aC w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,aC,bC,cd]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (aC w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (aC w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show aC w (qs.map (Nat.pow 2)) * 2 = aC w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1:(bif w.testBit q then 1 else 0).testBit (j' + 1) = false:=by
        apply Nat.testBit_eq_false_of_lt
        have:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1,Bool.false_or]
      change (aC w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show aC w (qs.map (Nat.pow 2)) * 2 = aC w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact dQ w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem d6 {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ak uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=bJ hlt hne
  have hQpos:0 < Q.length:=by
    by_contra hq0
    have he0:Q.length = 0:=by omega
    rw [he0,Nat.mul_zero] at hidx;omega
  let i:=idx / Q.length
  let j:=idx % Q.length
  have hi:i < P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm];exact hidx)
  have hj:j < Q.length:=Nat.mod_lt idx hQpos
  have eidx:i * Q.length + j = idx:=by rw [Nat.mul_comm];exact Nat.div_add_mod idx Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l,if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw=>hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩:=cM run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aB];exact hpi.2) (by rw [aB];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [aB] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bK run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aB,aB,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [aB,aB];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dv:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dv fuel mid (xs.take mid)) (dv fuel (Nat.sub n mid) (xs.drop mid))
def bv (l:List α):Index α:=dv 16 l.length l
def cN:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>sq xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cN l i else cN r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cO {fD:Index α} {i:Nat} {x:α} (h:cN fD i = some x) :
    x ∈ Index.flatten fD:=by
  induction fD generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact fv h
    | inr mid =>
      simp only [cN] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bR × List sv × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bR:=t.1
def Tabs.kws (t:Tabs):List sv:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def ff (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bR) (_kwms:Index iD)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (aj:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cN cuts i with
    | some c=>fc u k aj a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match sq perms (Nat.div d nl),cN nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=be aj a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bH l w) s))
    | _,_=>false
def aP:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aP ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def c6 (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index iD)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (I aG:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aF) then some hs
  else match hs with
    | h :: hs' => if ff u k n0 n1 nl cuts aO perms nx (I ++ aG) a b z ka kb h then some hs' else none
    | []=>none
def aQ (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index iD)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cP dY au kz:Nat) (I aG hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor au kz
  match c6 u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z true true (Nat.lor m0 (Nat.lor cP dY)) hs with
  | none=>none
  | some hs1 =>
  match c6 u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z true false (Nat.lor m0 cP) hs1 with
  | none=>none
  | some hs2 =>
  match c6 u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z false true (Nat.lor m0 dY) hs2 with
  | none=>none
  | some hs3 =>
  c6 u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z false false m0 hs3
def bG (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index iD)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cP b ub vb dY au:Nat) (I aG hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z0 cP dY au (Nat.xor (Nat.land ua ub) (Nat.land va vb)) I aG hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z1 cP dY au (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) I aG hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bB || mem1 z2 s then some hs2
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z2 cP dY au (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) I aG hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bB || mem1 z3 s then some hs3
    else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z3 cP dY au (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) I aG hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aQ false aF k rlen n0 n1 nl cuts aO perms nx a b z0 cP dY au (Nat.land (Nat.land ua ub) (Nat.lor va vb)) I aG hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
    else aQ false aF k rlen n0 n1 nl cuts aO perms nx a b z1 cP dY au (Nat.land (Nat.lor ua ub) (Nat.land va vb)) I aG hs1
def gr (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index iD)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cP:Nat) (I:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dY) :: bs,_ :: aG,_ :: sfs,aR,hs =>
    let lu:=match sfs with | x :: _=>x | []=>0
    let au:=Nat.lor aR lu
    match bG u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cP b ub vb dY au I aG hs with
    | none=>none
    | some hs' => gr u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cP (b :: I) bs aG sfs (Nat.lor aR dY) hs'
  | _,_,_,_,hs=>some hs
def ip (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index iD)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (I:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cP) :: as,_ :: asWs,_ :: sfs,aR,hs =>
    match gr u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cP I as asWs sfs aR hs with
    | none=>none
    | some hs' => ip u aF k rlen n0 n1 nl cuts aO perms nx s (a :: I) as asWs sfs (Nat.lor aR cP) hs'
  | _,_,_,_,hs=>some hs
def pL (u:Bool) (bX bd cq aF:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bt bX bd w PM
  let vw:=Nat.mul (aC w QM) cq
  let vw' := bif u then vw else Nat.sub aF vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def lv (u:Bool) (T:Nat) (k n0 n1 nl bX bd cq aF:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aO:Index iD)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(oB s && !(mem1 T s)) then none
  else
    let cU:=s.map (pL u bX bd cq aF PM QM)
    ip u aF k (s.length - 2) n0 n1 nl cuts aO perms nx s [] cU s (aP cU) 0 hs
def cj (u:Bool) (T k n0 n1 nl bX bd cq aF:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aO:Index iD) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match lv u T k n0 n1 nl bX bd cq aF PM QM cuts aO perms nx s hs with
    | none=>false
    | some hs' => cj u T k n0 n1 nl bX bd cq aF PM QM cuts aO perms nx ss hs'
abbrev ap (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,ky u R T c) ∧ t.kws.all (pJ T) = true ∧ t.perms.all (gj T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def en (T:Nat) (t:Tabs):Bool :=
  t.kws.all (pJ T) && t.perms.all (gj T) &&
  t.mts.all (fun p=>Nat.blt p 64 && fB T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(fB T n))
theorem ai {u R T t} (hc : ∀ c ∈ t.cuts,ky u R T c) (h:en T t = true):ap u R T t:=by
  simp only [en,gM,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem gt {u R T t k az o aj a b ja jb i} {ct:Index bR} {nx:Index (List Nat)} (ht:ap u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ s ∈ az,ak u (W T) k (s.map W).toFinset)
    (ho4:fw u o = true) (nk:(bE aj a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ be aj a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:ff u k t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bv (t.kws.map bF)) t.perms nx aj a b (nb o a b) ja jb i = true) :
    ak u (W T) k (bE aj a b (nb o a b) ja jb).toFinset:=by
  unfold ff at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:sq t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) az.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cN nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) az.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dU,hall0⟩:=hi
        have hall : ∀ x ∈ be aj a b (nb o a b) ja jb,mem1 (bH l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (fv hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [gj,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← d5]
        apply gF l hsym
        have iM:(((be aj a b (nb o a b) ja jb).map (bH l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((be aj a b (nb o a b) ja jb).map (bH l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bH l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,eS l hlt5 he⟩
          exact hgen _ (ir nk)
        have hcard:(s.map W).toFinset.card ≤ (((be aj a b (nb o a b) ja jb).map (bH l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dU]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le iM hcard]
        exact hn s (hnx ▸ cO hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cN ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact ik (ht.1 q (hct ▸ cO hg)) ho4 nk hi
def cY (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def aq (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem d7 (u:Bool) (P Q:List Nat):aq u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aN {u P Q m1 m2 l1 l2} (h1:aq u P Q m1 l1) (h2:aq u P Q m2 l2) :
    aq u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bC,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bq {u P Q x} (hx:cY u P Q x):aq u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem ly (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (aC w (Q.map (Nat.pow 2))) (aW Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cY u P Q (w,bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (aC w (Q.map (Nat.pow 2))) (aW N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=ge N w P
  have hvw:vw < 2 ^ (M * N):=dc N M (aC w (Q.map (Nat.pow 2))) (cA w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dR
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=gf N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [dd N M (aC w (Q.map (Nat.pow 2))) (cA w Q) i j hi hj,dQ w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dS hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aE,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cC,etu,etv']
    simp only [↓reduceIte]
theorem eW (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cY u P Q x) →
    aq u P Q ((aP ws).headD 0) (ws.map Prod.fst)
  | [],_=>d7 u P Q
  | x :: xs,hxs=>by
    have ih:=eW u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bq (hxs x (List.mem_cons_self ..))
    unfold aP
    cases hs:aP xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bC,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aN hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aN hx ih
theorem d8 {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    aq u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem fg {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    aq u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dR
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aE,dS hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cC,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bh (aj:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((aj ++ z :: aI ja a (aI jb b [])).map W).toFinset = (bE aj a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bE,aI,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem c7 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {I aG hs hs' : List Nat} {extra:List Nat}
    (ht:ap u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,ak u (W T0) k (sx.map W).toFinset)
    (ho4:fw u o = true) (nk:(bE (I ++ aG) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ be (I ++ aG) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (I ++ aG).length) (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (hmc:aq u t.mts t.xts m ((I ++ aG) ++ extra))
    (hefin:(((I ++ aG) ++ extra).map W).toFinset = (bE (I ++ aG) a b (nb o a b) ja jb).toFinset)
    (hbr:c6 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bv (t.kws.map bF)) t.perms nx
      I aG a b (nb o a b) ja jb m hs = some hs') :
    ak u (W T0) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  unfold c6 at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:ff u k t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bv (t.kws.map bF)) t.perms nx (I ++ aG) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact gt ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact d6 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem fa {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cP dY au kz:Nat} {I aG hs hs' : List Nat}
    (ht:ap u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,ak u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (I ++ aG)).Perm s)
    (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:aq u t.mts t.xts au (I ++ aG))
    (hka:aq u t.mts t.xts cP [a]) (hkb:aq u t.mts t.xts dY [b])
    (hkz:aq u t.mts t.xts kz [nb o a b])
    (hchk:aQ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bv (t.kws.map bF)) t.perms nx
      a b (nb o a b) cP dY au kz I aG hs = some hs') :
    ak u (W T0) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:fw u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [fw,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (I ++ aG)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bE (I ++ aG) a b z ja jb).Nodup:=by
    have n1:=cF jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aI jb (W b) ((I ++ aG).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aI,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cF ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (I ++ aG)).map W:=by
      rcases db hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases db h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ be (I ++ aG) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases gw hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aQ at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (I ++ aG).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aF:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=az.length
  set cuts:=ct
  set aO:=bv (t.kws.map bF)
  set m0:=Nat.lor au kz
  cases h1:c6 u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z true true (Nat.lor m0 (Nat.lor cP dY)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:c6 u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z true false (Nat.lor m0 cP) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:c6 u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z false true (Nat.lor m0 dY) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (aN hkR hkz) (bh (I ++ aG) a b z false false) hchk
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hkb;rwa [List.append_assoc] at h) (bh (I ++ aG) a b z false true) h3
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hka;rwa [List.append_assoc] at h) (bh (I ++ aG) a b z true false) h2
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) (aN hka hkb);rwa [List.append_assoc] at h) (bh (I ++ aG) a b z true true) h1
theorem gg {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a ua va cP b ub vb dY au o:Nat} {ja jb:Bool}
    {I aG hs hs_out:List Nat}
    (ht:ap u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,ak u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (I ++ aG)).Perm s) (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (ha:cY u t.mts t.xts (a,ua,va,cP)) (hb:cY u t.mts t.xts (b,ub,vb,dY))
    (hkR:aq u t.mts t.xts au (I ++ aG))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dn)
    (hpk:bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bv (t.kws.map bF)) t.perms nx
      s a ua va cP b ub vb dY au I aG hs = some hs_out) :
    ak u (W T) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    fa ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bq ha) (bq hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bG at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s then some hs
        else aQ false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bv (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cP dY au (Nat.land (Nat.land ua ub) (Nat.lor va vb)) I aG hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bj hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=d8 (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aE,aE,bC,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aE,aE];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bj hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=d8 (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aE,bC,aE,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bC,bC];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s then some hs
        else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bv (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cP dY au (Nat.xor (Nat.land ua ub) (Nat.land va vb)) I aG hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s then some hs1
          else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bv (t.kws.map bF)) t.perms nx
            a b (Nat.lor a b) cP dY au (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) I aG hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bv (t.kws.map bF)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cP dY au (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) I aG hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=fg (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aE,aE];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=fg (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bC,bC];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=fg (u:=true) (z:=nb 2 a b) (@cc ua ub _ ha.1) (@cc va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bI,bI,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cC,aE,cC,aE]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bB || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=fg (u:=true) (z:=nb 3 a b) (@cc ub ua _ hb.1) (@cc vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bI,bI,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cC,aE,cC,aE]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem gP {u:Bool} {aF k rlen n0 n1 nl:Nat} {cuts:Index bR} {aO:Index iD}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cP:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs I:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cY u P Q x) → aq u P Q aR I →
    gr u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cP I ws wsWs (aP ws) aR hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (au:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
      aq u P Q au (pW ++ bW) ∧
      bG u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cP w.1 w.2.1 w.2.2.1 w.2.2.2 au pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs I aR hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cY u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cY u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=eW u P Q tl htl
      unfold gr at hgo
      cases hst:aP tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aP l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aP;cases aP tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aP (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aP;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:aq u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aN hkP hsf_cov
        cases hpk_eq:bG u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cP hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aR sf) I tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨I,tlWs,Nat.lor aR sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : aq u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: I):=by
              have hc:=aN (bq hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : gr u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cP (hd.1 :: I) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: I) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,au,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem kB {u:Bool} {aF k rlen n0 n1 nl:Nat} {cuts:Index bR} {aO:Index iD}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs I:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cY u P Q x) → aq u P Q aR I →
    ip u aF k rlen n0 n1 nl cuts aO perms nx s I ws wsWs (aP ws) aR hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (au:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
        aq u P Q au (pW ++ bW) ∧
        bG u aF k rlen n0 n1 nl cuts aO perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 au pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (au:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
        aq u P Q au (pW ++ bW) ∧
        bG u aF k rlen n0 n1 nl cuts aO perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 au pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs I aR hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cY u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cY u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold ip at hgo
      cases hst:aP tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aP l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aP;cases aP tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aP (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aP;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:gr u aF k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 I tl tlWs (sf :: sfs) aR hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:gr u aF k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 I tl tlWs (aP tl) aR hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩:=gP tl tlWs I aR hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,au,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩:=gP tl tlWs I aR hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,au,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : aq u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: I):=by
              have hc:=aN (bq hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : ip u aF k rlen n0 n1 nl cuts aO perms nx s (hd.1 :: I) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: I) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: I) ++ tl.map Prod.fst).Perm (I ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,au,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,au,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem pF {u R T E t k az s hs hs_out} {ct:Index bR} {nx:Index (List Nat)} (hB:bn T R E = true) (ht:ap u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ sx ∈ az,ak u (W T) k (sx.map W).toFinset)
    (h:lv u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aW t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bv (t.kws.map bF)) t.perms nx s hs = some hs_out) :
    ak u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bP hB
  unfold lv at h
  dsimp only at h
  cases hpre:oB s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=ij ha
    have lt:=(iF ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=lB (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cU:=s.map (pL u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aW t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cU.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cU,cY u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact ly u t.mts t.xts (lt w hw)
    apply il ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dU
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cU,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cU,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : ip u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bv (t.kws.map bF)) t.perms nx
        s [] cU s (aP cU) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=kB cU s [] 0 hs hs_out hfst.symm hwinfo (d7 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW au hs' hs_r o ja jb},
        cY u t.mts t.xts (p1,u1,v1,k1) → cY u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        aq u t.mts t.xts au (pW ++ bW) →
        bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bv (t.kws.map bF)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 au pW bW hs' = some hs_r →
        aL u o → W (nb o p1 p2) = bA d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ak u (W T) k (bE (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW au hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact gg ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,au,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,au,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dU;unfold bc at h
        cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (iE d a c) fits
      have e:(bc (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold bc bE;rw [iE];ext v;cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dU;unfold bc at h
        cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=im hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [iE];exact (fF hd _ _).symm) fits
      have e:(bc (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) c a (nb (dt d) c a) kb ka).toFinset:=by
        unfold bc bE;rw [iE,fF hd];ext v;cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem da {u R T E t k az} {ct:Index bR} {nx:Index (List Nat)} (hB:bn T R E = true) (ht:ap u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ sx ∈ az,ak u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cj u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aW t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bv (t.kws.map bF)) t.perms nx Ws hs = true →
    dq u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cj at hl
    cases h1:lv u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aW t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bv (t.kws.map bF)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact pF hB ht hct hnx hn h1
      · exact da hB ht hct hnx hn ss hs' hl st hst
def iI (t:Tabs) (n0 n1 bX M N bd cq aF:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bd (Nat.pow 2 t.xts.length) &&
  Nat.beq bX (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cq (aW t.xts.length t.mts.length) &&
  Nat.beq aF (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def eZ (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bX M N bd cq aF:Nat) (PM QM:List Nat) (cuts:Index bR) (aO:Index iD):Prop :=
  bn T R E = true ∧ ap u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bd = Nat.pow 2 t.xts.length ∧
  bX = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cq = aW t.xts.length t.mts.length ∧
  aF = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aO = bv (t.kws.map bF)
theorem O {u R T E t n0 n1 bX M N bd cq aF PM QM cuts} (hB:bn T R E = true) (ht:ap u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:iI t n0 n1 bX M N bd cq aF PM QM = true) :
    eZ u R T E t n0 n1 bX M N bd cq aF PM QM cuts (bv (t.kws.map bF)):=by
  simp only [iI,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dV {u R T E t k az Wpart n0 n1 nl bX M N bd cq aF PM QM cuts aO} {nx:Index (List Nat)}
    (hs:List Nat) (hC:eZ u R T E t n0 n1 bX M N bd cq aF PM QM cuts aO)
    (hI:dq u T k az) (hnl:nl = az.length) (hnx:(Index.flatten nx) = az)
    (h:cj u T k n0 n1 nl bX bd cq aF PM QM cuts aO t.perms nx Wpart hs = true) :
    dq u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact da hB ht ecuts hnx hI Wpart hs h
def lC (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def lp (T:Nat):Nat:=if T.testBit 0 then T ^^^ bB else T
def ay:List aK:=bg [0,1,2,3,4,5]
def cg (r:aT) (i:Fin 6):Bool:=bit r (ay.getD i.val zero)
theorem lx:List.ofFn (fun i:Fin 6=>ay.getD i.val zero) = ay:=rfl
theorem ls (r:aT):List.ofFn (cg r) = ay.map (bit r):=by rw [← lx,List.map_ofFn];rfl
theorem kx : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp:=p.isLt
  have hb : ∀ (k:Nat),(if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k:=by
    intro k;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem eV (r:aT) (i:Fin 6):cg r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (aB r (xN 0)).trans (eY 0 r)
  | ⟨1,_⟩=>exact (aB r (xN 1)).trans (eY 1 r)
  | ⟨2,_⟩=>exact (aB r (xN 2)).trans (eY 2 r)
  | ⟨3,_⟩=>exact (aB r (xN 3)).trans (eY 3 r)
  | ⟨4,_⟩=>exact (aB r (xN 4)).trans (eY 4 r)
  | ⟨5,_⟩=>exact (aB r (xN 5)).trans (eY 5 r)
theorem iB (r:aT):PEqualNP.MetaComplexity.tableIndex (cg r) = r.val:=by
  have he:cg r = fun i:Fin 6=>r.val.testBit i.val:=funext (eV r)
  rw [he];exact kx r
theorem gl (T:Nat) : ∀ r:aT,bit r (W T) = lC T (cg r):=by
  intro r;rw [aB];simp only [lC,iB]
theorem ig (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aT) :
    bit r ((bN C.gates ay).getD i zero) = (C.wires (List.ofFn (cg r))).getD i false:=by
  rw [← iG,fe _ _ _ (fun g hg=>(h g hg).1),ls];rfl
def ic (b0 b1 b2 b3 b4 b5:Bool):aT :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem fA (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cg (ic b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [eV]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0:=bif b0 then 1 else 0
  set a1:=bif b1 then 1 else 0
  set a2:=bif b2 then 1 else 0
  set a3:=bif b3 then 1 else 0
  set a4:=bif b4 then 1 else 0
  set a5:=bif b5 then 1 else 0
  have h1:(bif b1 then 2 else 0) = 2 * a1:=by cases b1 <;> rfl
  have h2:(bif b2 then 4 else 0) = 4 * a2:=by cases b2 <;> rfl
  have h3:(bif b3 then 8 else 0) = 8 * a3:=by cases b3 <;> rfl
  have h4:(bif b4 then 16 else 0) = 16 * a4:=by cases b4 <;> rfl
  have h5:(bif b5 then 32 else 0) = 32 * a5:=by cases b5 <;> rfl
  have c0:a0 ≤ 1:=by cases b0 <;> decide
  have c1:a1 ≤ 1:=by cases b1 <;> decide
  have c2:a2 ≤ 1:=by cases b2 <;> decide
  have c3:a3 ≤ 1:=by cases b3 <;> decide
  have c4:a4 ≤ 1:=by cases b4 <;> decide
  have c5:a5 ≤ 1:=by cases b5 <;> decide
  rw [h1,h2,h3,h4,h5,Nat.mod_eq_of_lt (by omega),Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  match i with
  | ⟨0,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega];cases b0 <;> rfl
  | ⟨1,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega];cases b1 <;> rfl
  | ⟨2,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega];cases b2 <;> rfl
  | ⟨3,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega];cases b3 <;> rfl
  | ⟨4,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega];cases b4 <;> rfl
  | ⟨5,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega];cases b5 <;> rfl
theorem gh (x:Fin 6 → Bool) :
    cg (ic (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [fA]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem gm {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bN C.gates ay).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = lC T x:=by
  have heq' : (bN C.gates ay).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← gh x]
  change (C.wires (List.ofFn (cg (ic (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← ig C h C.output (ic (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',gl]
theorem kt {T_raw:Nat} {E} (hB:bn (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aV g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = lC T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aV g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw)) k ay.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bB else T_raw
  have b:=bP hB
  have goalEq:(bN C.gates ay).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aT:=⟨j,hj⟩
    exact (ig C legal C.output r).trans ((computes (cg r)).trans (gl T_raw r).symm)
  have hnorm:cu u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(aB 0 T_raw).trans hb0
      rw [ht,gE hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bB:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(aB 0 T_raw).trans hb0
      rw [ht];unfold cu;simp only [hbw,Bool.true_and,ite_true]
      apply aY;intro r;rw [co,aB,aB]
      have hfr:bB.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=c8 (u:=u) (bN C.gates ay) C.output
  unfold cK at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=kA (u:=u) C.gates ay legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ay at sub
  rw [h9 b.2.2.2.1] at sub
  have eq:S = ay.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact dl run ay a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem iK {u:Bool} {T L:Nat} {E} (hB:bn T [0,1,2,3,4,5] E = true) (low:ii u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ay.toFinset:=by
  intro k small run
  have nd:ay.Nodup:=(bP hB).2.2.1
  have steps:=fK run ay nd rfl
  obtain ⟨q,ae,built,hit,_⟩:=dz (bT (bP hB).2.2.2.2.2) steps (ay.map ag) Reach.start (fun _ h=>Or.inl h)
  have cZ:=low q ae built hit
  omega
theorem io (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bD (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dU:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dU]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dU ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dU,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact io g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma cl (gs:List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,aV g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [aV,h,Bool.true_eq_false] at this
private lemma dT (gs:List Gate) (h:gs.countP aV = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ aV g = true ∧
      (∀ x ∈ pre,aV x = false) ∧ (∀ x ∈ post,aV x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:aV g
    · simp only [hg,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨pre,g',post,eq,hg',hp,hq⟩:=ih h
      refine ⟨g :: pre,g',post,by rw [eq];rfl,hg',?_,hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg,↓reduceIte] at h
      refine ⟨[],g,gs,rfl,hg,fun _ h' => False.elim (List.not_mem_nil h'),?_⟩
      intro x hx
      have hz0:gs.countP aV = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:aV x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cI (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma cG (p q:Nat) (hle:p &&& q = p) :
    ∀ i,(List.ofFn fun j:Fin 6=>p.testBit j).getD i false = true →
      (List.ofFn fun j:Fin 6=>q.testBit j).getD i false = true:=by
  intro i hi
  have hi6:i < 6:=by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn];omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he:(p &&& q).testBit i = p.testBit i:=congrArg (fun z=>z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma d9 {wa wb:List Bool} {va vb:Bool} (dU:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dU ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dU,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hi
      exact Bool.noConfusion hi
private lemma cf (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j=>wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j=>wa.getD j false) = true:=by
  intro hv
  rw [hg] at hv ⊢
  cases hin:g.inputs with
  | nil=>simp only [List.map_nil,List.headD_nil,GateOp.eval];decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa:wa.getD idx false = true:=by cases hq:wa.getD idx false;exact absurd hq hwt;rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma fb (gs:List Gate) :
    gs.countP aV + gs.countP (fun q => !aV q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aV g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def oz (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dy {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (lp T) Tp = true)
    (hnm:oz T p0 p1 p2 p3 = true)
    (hB:bn Tp [0,1,2,3,4,5] E = true)
    (hf:ii true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (lC T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bB else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bn (if T.testBit 0 then T ^^^ bB else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [oz,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP aV:=by
    by_contra hlt2
    have hle1:C.gates.countP aV ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct];unfold lC;have:=kx ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aV) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aV g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bD C.gates (cl C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cG p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aV = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dT C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [aV,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit : ∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        bD pre (cl pre lgpre hpre) (x p0) (x p1) rfl (cG p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bD pre (cl pre lgpre hpre) (x p1) (x p2) rfl (cG p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bD pre (cl pre lgpre hpre) (x p2) (x p3) rfl (cG p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cI,cI];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cI,cI];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=cf g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=cf g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=d9 l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bD post (cl post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=cf g hgop hpre01 hv1
        have hstep01:=d9 l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bD post (cl post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=fb C.gates
  have lt:C.gates.countP (fun q => !aV q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=kt hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact iK hB hf k (by omega) (hTpEq ▸ run)
def d4 (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: d4 base n (Nat.div w base)
def iq (base sr:Nat) (su:List Nat):List Nat :=
  su.flatMap (d4 base sr)
def fh (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cv (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else fB (xN (Nat.sub (Nat.div c 2) 1)) r ^^ fB c 0
def fi (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cv (fh m i) r then Nat.pow 2 i else 0)) 0) 64

def dC (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=fh m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>fB (xN i) (fi m r) == cv c r)) &&
  (List.range 64).all (fun r=>let q:=fi m r;fB d q && ((fB T q ^^ fl) == fB G r))
theorem al {R T R' E' G d k vs m fl} (b:bn G R' E' = true) (lo:ii true R' G k)
    (h:dC R T R' G d vs m fl = true):cD true R T (d,k,vs,fl):=by
  have bp:=bP b
  simp only [dC,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,gM] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aT → aT:=fun r=>⟨fi m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aT):bit (f r) (W d) = true:=(aB _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bg R,H true ((bg R').map ag) (af f (ag a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=fh m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cv c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [aB]
      exact (he r.val r.isLt).trans (by simp only [cv,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:H true ((bg R').map ag) (ag (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:af f (ag (W (xN i))) = fun r=>bit r (W (xN j)) ^^ fB c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ fB c 0)
        rw [aB,aB]
        exact (he r.val r.isLt).trans (by simp only [cv,hc,Bool.cond_false,j,gM])
      rw [e]
      cases hp:fB c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bz rfl av
  have e:af f (ag (W T)) = if fl then fE (ag (W G)) else ag (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [aB]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (aB _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (fi m r.val) = !(bit r (W G))
      rw [aB,← hr,Bool.not_not]
  refine ⟨⟨f,bg R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bT bp.2.2.2.2.2
    · intro hc
      apply bT bp.2.2.2.2.2
      rw [← ci (ag (W G))]
      exact bO hc
  · rw [e]
    cases fl
    · exact lo
    · intro p ae hp ha
      change H true ae (fE (ag (W G))) at ha
      have hh:=bz rfl ha
      rw [ci] at hh
      exact lo p ae hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=iq b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bv ((U b n ws).take len)
def PX (radix len b n:Nat) (ws:List Nat):Index (Nat × Nat) :=
  bv (((U b n ws).take len).map fun w=>(Nat.div w radix,Nat.mod w radix))
def gq (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let aj:=Nat.div w base
    let gates:=(d4 256 count aj).map gq
    (Nat.div head 8,gates) :: JC base fuel (Nat.div aj (Nat.pow 256 count))
def eo (dict:Index Nat) (cZ:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cZ then eo dict cZ xs ((cN dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: eo dict cZ xs ((row.take (Nat.sub x cZ)).reverse)
def F (dict:Index Nat) (cZ:Nat) (ws:List Nat):List (List Nat) :=
  eo dict cZ ws []
abbrev L:=dq true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=go true
theorem S {T R E t n0 n1 bX M N bd cq aF PM QM cuts aO k pE nl} {nx:Index (List Nat)}
    (hc:eZ true R T E t n0 n1 bX M N bd cq aF PM QM cuts aO)
    (hp:L T k pE) (hn:nl = pE.length) (hx:Index.flatten nx = pE)
    (d:List (List Nat)) (hs:List Nat)
    (h:cj true T k n0 n1 nl bX bd cq aF PM QM cuts aO t.perms nx d hs = true) :
    L T (k + 1) d :=
  dV hs hc hp hn hx h
abbrev bw:=BinaryTree (Option Nat)
abbrev V (value:Nat):bw := .node (some value) .nil .nil
abbrev J (left right:bw):bw := .node none left right
def dr:Nat → Nat → List Nat → List bw → bw
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let aj:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dr fuel aj more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dr fuel aj xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):bw :=
  dr len shape (U b n ws) []
def el:bw → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then el l (Nat.div w 2) else el r (Nat.div w 2)
def dw (fD:bw) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,aj):=el fD w
      if Nat.beq v escape then Nat.mod aj b :: dw fD escape b fuel (Nat.div aj b)
      else v :: dw fD escape b fuel aj
def Y (fD:bw) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dw fD escape b 512)
def G (base:Nat) (pairs:Index (Nat × Nat)) (tokens:List Nat):List Nat :=
  tokens.flatMap fun h =>
    if Nat.blt h base then [h]
    else match cN pairs (Nat.sub h base) with
      | some (a,b)=>[a,b]
      | none=>[]
abbrev A R T (ss:List ab) := ∀ s ∈ ss,cD true R T s
theorem aU {R T}:A R T []:=fun _ h=>by cases h
theorem an {R T s ss} (h:cD true R T s) (hs:A R T ss) :
    A R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem lz {R T a b} (ha:A R T a) (hb:A R T b) :
    A R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bn T R E = true
abbrev Lo R T k:=ii true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  eZ true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aW n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ac (z:List ab):Index (Nat × List (Nat × Nat × Nat)) → Index bR
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (aw true z))
  | .node (.inr k) l r=>Index.branch k (ac z l) (ac z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem D (z b):Index.flatten (ac z b) = (Index.flatten b).map (aw true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ac,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 86 18446744073709551616 32 [0x55f555f500f000f055d055d055d055d055555555000000005544554455445544550055005500550050f050f050f050f050505050f0f0f0f0505050505050505044cc44cc44cc44cc44c444c444c444c444444444cccccccc444444444444444440cc40cc40cc40cc3322332233223322330033003300330030f030f030f030f0303030303030303022222222222222220e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a00ff00ff0000000000f000f0f0f0f0f000f000f000f000f000ee00ee00ee00ee00cc00cccccccccc00cc00cc00cc00cc00c000c0cccccccc00aa00aa00aa00aa004400440044004400000000ffff000000000000ff00ff00,0xeeaaeeaaeeaaeeaaecececececececece0e0e0e0e0e0e0e0dcdcdcdcdcdcdcdcdc50dc50dc50dc50d0d0d0d0d0d0d0d0cf8acf8acf8acf8accfcccfcccfcccfccccccccccccccccccc88cc88cc88cc88cc00cc00cccccccccc00cc00cc00cc00c0c0c0c0c0c0c0c0bafabafabafabafababababa30303030af00af00af00af00aafaaafaaafaaafaaafaaafa00f000f0aaeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaa0000aaaa0000aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aa00aa00aa00a2a2a2a2a2a2a2a2a0f0a0f0a0f0a0f0a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a08c8c8c8c8c8c8c8c88888888cccccccc8888888888888888,0xffffffffffff0000ffffffff00f000f0ffffffff00000000ffffff00ffffff00ffff0000ffff0000fff0fff0fff0fff0ffccffccffccffccffaaffaaffaaffaaffaaffaaff00ff00ff55ff55ff00ff00ff50ff50ff50ff50ff44ff44ff44ff44ff0fff0f00000000ff0f0000ff0f0000ff00ff00ff00ff00ff00ff0000000000fcfcfcfcfcfcfcfcfafafafafafafafaf0f0f0f0f0f0f0f0f050f050f050f050f000f000f0f0f0f0eeeeeeeeeeeeeeee]
def gy:=0xacacacacacacacac
def iO:List Nat:=[0,1,2]
def pN:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem iN:Bp gy iO pN:=by decide +kernel
def oD:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kE:A iO gy oD :=
  aU
def pM:=(BC [])
def sw:=ac oD pM
def pO:Tabs:=((Index.flatten pM).map (aw true oD),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pP:ap true iO gy pO :=
  ai (ad kE (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oE:Cf iO gy pN pO 0 4 4 sw:=O iN pP (D _ _) (by decide +kernel)
def pQ:=F Wd 86 ((U 128 73 [0x10dbac]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oC:Lo iO gy 3:=by
  have f2:=S oE (nx:=B []) (nl:=0) (Z gy 1) rfl rfl
  have q2:L gy 2 pQ:=(f2 pQ (U 2 512 []) (by decide +kernel))
  exact X iN q2 (by decide +kernel)
def fS:=0xaaacaaacaaacaaac
def iv:List Nat:=[0,1,2,3]
def qe:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem oP:Bp fS iv qe:=by decide +kernel
def qi:List ab:=[(0xf0f,3,[0,1,3],false)]
def oQ:List ab:=qi
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kO:A iv fS oQ :=
  (show A iv fS qi from an (al (m:=0x6042) iN oC (by decide +kernel)) (aU))
def qd:=(BC (JC 16 1 0x0))
def sA:=ac oQ qd
def qf:Tabs:=((Index.flatten qd).map (aw true oQ),[],[],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qg:ap true iv fS qf :=
  ai (ad kO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oR:Cf iv fS qe qf 1 8 8 sA:=O oP qg (D _ _) (by decide +kernel)
def qh:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sz:Lo iv fS 4:=by
  have f3:=S oR (nx:=B []) (nl:=0) (Z fS 2) rfl rfl
  have q3:L fS 3 qh:=(f3 qh (U 2 512 [0x0]) (by decide +kernel))
  exact X oP q3 (by decide +kernel)
def fr:=0x5656565656565656
def jJ:List Nat:=[0,1,2]
def qQ:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem kT:Bp fr jJ qQ:=by decide +kernel
def o5:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kU:A jJ fr o5 :=
  aU
def qP:=(BC [])
def sI:=ac o5 qP
def qS:Tabs:=((Index.flatten qP).map (aw true o5),[],[[],[1]],[1,2,4,6],[0,3,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qT:ap true jJ fr qS :=
  ai (ad kU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gz:Cf jJ fr qQ qS 0 4 4 sI:=O kT qT (D _ _) (by decide +kernel)
def s9:bw:=K 15 0x7924 128 585 [0xcd5eb0c86dd645]
def kV:=F Wd 86 ((U 128 73 [0x22ac]).take 2)
def sJ:=(B kV)
def kW:=F Wd 86 (Y s9 102 128 [0x470d763])
def sK:=(B kW)
def qU:=F Wd 86 ((U 128 73 [0x10dbac]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qR:Lo jJ fr 4:=by
  have f1:=S gz (nx:=B []) (nl:=0) (Z fr 0) rfl rfl
  have q1:L fr 1 kV:=(f1 kV (U 2 512 []) (by decide +kernel))
  have e1:1 = kV.length:=by decide +kernel
  have f2:=S gz (nx:=sJ) q1 e1 rfl
  have q2:L fr 2 kW:=(f2 kW (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = kW.length:=by decide +kernel
  have f3:=S gz (nx:=sK) q2 e2 rfl
  have q3:L fr 3 qU:=(f3 qU (U 8 170 [0x30a1]) (by decide +kernel))
  exact X kT q3 (by decide +kernel)
def ft:=0x2c2c2c2c2c2c2c2c
def kh:List Nat:=[0,1,2]
def rA:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem k6:Bp ft kh rA:=by decide +kernel
def pj:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k7:A kh ft pj :=
  aU
def ry:=(BC [])
def sM:=ac pj ry
def rC:Tabs:=((Index.flatten ry).map (aw true pj),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rD:ap true kh ft rC :=
  ai (ad k7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gA:Cf kh ft rA rC 0 3 5 sM:=O k6 rD (D _ _) (by decide +kernel)
def ta:bw:=K 21 0x1f2164 128 585 [0xb11981d5a1b7cd01ebc]
def k8:=F Wd 86 ((U 128 73 [0x437959eb7]).take 5)
def sN:=(B k8)
def k9:=F Wd 86 (Y ta 102 128 [0x1526cf6d76c7])
def sO:=(B k9)
def rE:=F Wd 86 ((U 128 73 [0x10dbac]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rB:Lo kh ft 4:=by
  have f1:=S gA (nx:=B []) (nl:=0) (Z ft 0) rfl rfl
  have q1:L ft 1 k8:=(f1 k8 (U 2 512 []) (by decide +kernel))
  have e1:2 = k8.length:=by decide +kernel
  have f2:=S gA (nx:=sN) q1 e1 rfl
  have q2:L ft 2 k9:=(f2 k9 (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = k9.length:=by decide +kernel
  have f3:=S gA (nx:=sO) q2 e2 rfl
  have q3:L ft 3 rE:=(f3 rE (U 4 256 [0x63]) (by decide +kernel))
  exact X k6 q3 (by decide +kernel)
def gb:=0x222c222c222c222c
def iw:List Nat:=[0,1,2,3]
def rN:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem pl:Bp gb iw rN:=by decide +kernel
def rR:List ab:=[(0xaaaa,4,[1,2,3],false)]
def pm:List ab:=rR
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lb:A iw gb pm :=
  (show A iw gb rR from an (al (m:=0x6421) kT qR (by decide +kernel)) (aU))
def rM:=(BC (JC 16 4 0x4714610451))
def sT:=ac pm rM
def rO:Tabs:=((Index.flatten rM).map (aw true pm),[],[],[2,3,5,9,13],[0,1,4,6,7,8,10,11,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rP:ap true iw gb rO :=
  ai (ad lb (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pn:Cf iw gb rN rO 4 5 11 sT:=O pl rP (D _ _) (by decide +kernel)
def rQ:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sS:Lo iw gb 5:=by
  have f4:=S pn (nx:=B []) (nl:=0) (Z gb 3) rfl rfl
  have q4:L gb 4 rQ:=(f4 rQ (U 4 256 [0x3805]) (by decide +kernel))
  exact X pl q4 (by decide +kernel)
def fu:=0x7c7c7c7c7c7c7c7c
def km:List Nat:=[0,1,2]
def rT:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem po:Bp fu km rT:=by decide +kernel
def pq:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lc:A km fu pq :=
  aU
def rS:=(BC [])
def sV:=ac pq rS
def rU:Tabs:=((Index.flatten rS).map (aw true pq),[],[[],[1]],[2,3,4,5,6],[0,1,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rV:ap true km fu rU :=
  ai (ad lc (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gB:Cf km fu rT rU 0 5 3 sV:=O po rV (D _ _) (by decide +kernel)
def tb:bw:=K 15 0x7914 128 585 [0x588901486df356]
def ld:=F Wd 86 ((U 128 73 [0x21a2]).take 2)
def sW:=(B ld)
def lf:=F Wd 86 (Y tb 102 128 [0xb5863])
def sX:=(B lf)
def rW:=F Wd 86 ((U 128 73 [0x10dbac]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sU:Lo km fu 4:=by
  have f1:=S gB (nx:=B []) (nl:=0) (Z fu 0) rfl rfl
  have q1:L fu 1 ld:=(f1 ld (U 2 512 []) (by decide +kernel))
  have e1:1 = ld.length:=by decide +kernel
  have f2:=S gB (nx:=sW) q1 e1 rfl
  have q2:L fu 2 lf:=(f2 lf (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = lf.length:=by decide +kernel
  have f3:=S gB (nx:=sX) q2 e2 rfl
  have q3:L fu 3 rW:=(f3 rW (U 4 256 [0xb1]) (by decide +kernel))
  exact X po q3 (by decide +kernel)
def gc:=0x4cf04cf04cf04cf0
def ix:List Nat:=[0,1,2,3]
def rY:List (Nat × Nat × Nat):=[(0,14,15),(1,8,10),(2,0,4),(3,2,10)]
theorem lg:Bp gc ix rY:=by decide +kernel
def r7:List ab:=[(0xaaaa,4,[1,2,3],false)]
def pt:List ab:=r7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lh:A ix gc pt :=
  (show A ix gc r7 from an (al (m:=0x6421) k6 rB (by decide +kernel)) (aU))
def rX:=(BC (JC 16 3 0x4314010))
def sY:=ac pt rX
def r0:Tabs:=((Index.flatten rX).map (aw true pt),[],[],[4,5,6,7,10,11,14],[0,1,2,3,8,9,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem r5:ap true ix gc r0 :=
  ai (ad lh (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pu:Cf ix gc rY r0 3 7 9 sY:=O lg r5 (D _ _) (by decide +kernel)
def r6:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rZ:Lo ix gc 5:=by
  have f4:=S pu (nx:=B []) (nl:=0) (Z gc 3) rfl rfl
  have q4:L gc 4 r6:=(f4 r6 (U 4 256 [0x9000]) (by decide +kernel))
  exact X lg q4 (by decide +kernel)
def gd:=0x4c4c4cf04c4c4cf0
def iy:List Nat:=[0,1,2,3,4]
def r9:List (Nat × Nat × Nat):=[(0,14,15),(1,8,10),(2,0,4),(3,2,10),(4,2,18)]
theorem pv:Bp gd iy r9:=by decide +kernel
def se:List ab:=[(0xaaaaaaaa,5,[1,2,3,4],false)]
def pw:List ab:=se
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem li:A iy gd pw :=
  (show A iy gd se from an (al (m:=0x86421) pl sS (by decide +kernel)) (aU))
def r8:=(BC (JC 16 4 0x6b16a10691))
def s3:=ac pw r8
def sa:Tabs:=((Index.flatten r8).map (aw true pw),[],[],[4,5,6,7,10,11,14,18,19,22,26,27,30],[0,1,2,3,8,9,12,13,15,16,17,20,21,23,24,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sb:ap true iy gd sa :=
  ai (ad li (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem px:Cf iy gd r9 sa 4 13 16 s3:=O pv sb (D _ _) (by decide +kernel)
def sd:=F Wd 86 ((U 128 73 [0x518f0dbac]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sZ:Lo iy gd 6:=by
  have f5:=S px (nx:=B []) (nl:=0) (Z gd 4) rfl rfl
  have q5:L gd 5 sd:=(f5 sd (U 4 256 [0x38055]) (by decide +kernel))
  exact X pv q5 (by decide +kernel)
def gC:=0xffacffacffacffac
def kn:List Nat:=[0,1,2,3]
def sh:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem py:Bp gC kn sh:=by decide +kernel
def pz:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lj:A kn gC pz :=
  aU
def sg:=(BC [])
def s5:=ac pz sg
def si:Tabs:=((Index.flatten sg).map (aw true pz),[],[],[2,3,5,7,8,9,10,11,12,13,14,15],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sj:ap true kn gC si :=
  ai (ad lj (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pA:Cf kn gC sh si 0 12 4 s5:=O py sj (D _ _) (by decide +kernel)
def sk:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4:Lo kn gC 4:=by
  have f3:=S pA (nx:=B []) (nl:=0) (Z gC 2) rfl rfl
  have q3:L gC 3 sk:=(f3 sk (U 2 512 []) (by decide +kernel))
  exact X py q3 (by decide +kernel)
def gD:=0xdd0cdd0cdd0cdd0c
def ko:List Nat:=[0,1,2,3]
def sm:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,2,6),(3,0,8)]
theorem pB:Bp gD ko sm:=by decide +kernel
def pC:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lk:A ko gD pC :=
  aU
def sl:=(BC [])
def s7:=ac pC sl
def sn:Tabs:=((Index.flatten sl).map (aw true pC),[],[],[2,3,8,10,11,12,14,15],[0,1,4,5,6,7,9,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem so:ap true ko gD sn :=
  ai (ad lk (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pD:Cf ko gD sm sn 0 8 8 s7:=O pB so (D _ _) (by decide +kernel)
def sp:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6:Lo ko gD 4:=by
  have f3:=S pD (nx:=B []) (nl:=0) (Z gD 2) rfl rfl
  have q3:L gD 3 sp:=(f3 sp (U 2 512 []) (by decide +kernel))
  exact X pB q3 (by decide +kernel)
def ea:=0x5c5c5c5c5c5c5c5c
def fN:List Nat:=[0,1,2]
def lE:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4)]
theorem eA:Bp ea fN lE:=by decide +kernel
def iP:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iQ:A fN ea iP :=
  aU
def lD:=(BC [])
def pR:=ac iP lD
def lF:Tabs:=((Index.flatten lD).map (aw true iP),[],[],[2,3,4,6],[0,1,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oF:ap true fN ea lF :=
  ai (ad iQ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kF:Cf fN ea lE lF 0 4 4 pR:=O eA oF (D _ _) (by decide +kernel)
def lG:=F Wd 86 ((U 128 73 [0x10dbac]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gR:Lo fN ea 3:=by
  have f2:=S kF (nx:=B []) (nl:=0) (Z ea 1) rfl rfl
  have q2:L ea 2 lG:=(f2 lG (U 2 512 []) (by decide +kernel))
  exact X eA q2 (by decide +kernel)
def dD:=0xdd5cdd5cdd5cdd5c
def eB:List Nat:=[0,1,2,3]
def lI:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem iR:Bp dD eB lI:=by decide +kernel
def lL:List ab:=[(0xff,3,[0,1,2],false)]
def iS:List ab:=lL
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iT:A eB dD iS :=
  (show A eB dD lL from an (al (m:=0x642) eA gR (by decide +kernel)) (aU))
def lH:=(BC (JC 16 1 0x0))
def pT:=ac iS lH
def lJ:Tabs:=((Index.flatten lH).map (aw true iS),[],[],[2,3,4,6,8,10,11,12,14,15],[0,1,5,7,9,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oG:ap true eB dD lJ :=
  ai (ad iT (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kG:Cf eB dD lI lJ 1 10 6 pT:=O iR oG (D _ _) (by decide +kernel)
def lK:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pS:Lo eB dD 5:=by
  have f4:=S kG (nx:=B []) (nl:=0) (Z dD 3) rfl rfl
  have q4:L dD 4 lK:=(f4 lK (U 2 512 [0x0]) (by decide +kernel))
  exact X iR q4 (by decide +kernel)
def dE:=0xf5f544f0f5f544f0
def eC:List Nat:=[0,1,2,3,4]
def lN:List (Nat × Nat × Nat):=[(0,10,11),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
theorem iU:Bp dE eC lN:=by decide +kernel
def lQ:List ab:=[(0xcccccccc,5,[0,2,3,4],false)]
def iV:List ab:=lQ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iW:A eC dE iV :=
  (show A eC dE lQ from an (al (m:=0x86412) iR pS (by decide +kernel)) (aU))
def lM:=(BC (JC 16 3 0x6a16910))
def pV:=ac iV lM
def lO:Tabs:=((Index.flatten lM).map (aw true iV),[],[],[4,5,6,7,10,14,16,18,20,21,23,24,26,28,29,31],[0,1,2,3,8,9,11,12,13,15,17,19,25,27])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oH:ap true eC dE lO :=
  ai (ad iW (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kH:Cf eC dE lN lO 3 16 14 pV:=O iU oH (D _ _) (by decide +kernel)
def lP:=F Wd 86 ((U 128 73 [0x518f0dbac]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pU:Lo eC dE 6:=by
  have f5:=S kH (nx:=B []) (nl:=0) (Z dE 4) rfl rfl
  have q5:L dE 5 lP:=(f5 lP (U 4 256 [0x9000]) (by decide +kernel))
  exact X iU q5 (by decide +kernel)
def dF:=0xaa0caa0caa0caa0c
def eD:List Nat:=[0,1,2,3]
def lS:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
theorem iX:Bp dF eD lS:=by decide +kernel
def lV:List ab:=[(0xcccc,3,[0,2,3],true)]
def iY:List ab:=lV
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iZ:A eD dF iY :=
  (show A eD dF lV from an (al (m:=0x6412) eA gR (by decide +kernel)) (aU))
def lR:=(BC (JC 16 1 0x0))
def pY:=ac iY lR
def lT:Tabs:=((Index.flatten lR).map (aw true iY),[],[],[2,3,9,11,13,15],[0,1,4,5,6,7,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oI:ap true eD dF lT :=
  ai (ad iZ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kI:Cf eD dF lS lT 1 6 10 pY:=O iX oI (D _ _) (by decide +kernel)
def lU:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pX:Lo eD dF 4:=by
  have f3:=S kI (nx:=B []) (nl:=0) (Z dF 2) rfl rfl
  have q3:L dF 3 lU:=(f3 lU (U 2 512 [0x0]) (by decide +kernel))
  exact X iX q3 (by decide +kernel)
def ec:=0xeec0eec0eec0eec0
def fO:List Nat:=[0,1,2,3]
def lX:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem gS:Bp ec fO lX:=by decide +kernel
def i0:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i3:A fO ec i0 :=
  aU
def lW:=(BC [])
def pZ:=ac i0 lW
def lZ:Tabs:=((Index.flatten lW).map (aw true i0),[],[],[6,7,9,10,11,13,14,15],[0,1,2,3,4,5,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oJ:ap true fO ec lZ :=
  ai (ad i3 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kJ:Cf fO ec lX lZ 0 8 8 pZ:=O gS oJ (D _ _) (by decide +kernel)
def l0:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lY:Lo fO ec 4:=by
  have f3:=S kJ (nx:=B []) (nl:=0) (Z ec 2) rfl rfl
  have q3:L ec 3 l0:=(f3 l0 (U 2 512 []) (by decide +kernel))
  exact X gS q3 (by decide +kernel)
def ed:=0x1130113011301130
def fP:List Nat:=[0,1,2,3]
def l4:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
theorem gT:Bp ed fP l4:=by decide +kernel
def i4:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i5:A fP ed i4 :=
  aU
def l3:=(BC [])
def p4:=ac i4 l3
def l6:Tabs:=((Index.flatten l3).map (aw true i4),[],[],[4,5,8,12],[0,1,2,3,6,7,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oK:ap true fP ed l6 :=
  ai (ad i5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kK:Cf fP ed l4 l6 0 4 12 p4:=O gT oK (D _ _) (by decide +kernel)
def l7:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l5:Lo fP ed 4:=by
  have f3:=S kK (nx:=B []) (nl:=0) (Z ed 2) rfl rfl
  have q3:L ed 3 l7:=(f3 l7 (U 2 512 []) (by decide +kernel))
  exact X gT q3 (by decide +kernel)
def dG:=0xeef0eef0eef0eef0
def eE:List Nat:=[0,1,2,3]
def l9:List (Nat × Nat × Nat):=[(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem gU:Bp dG eE l9:=by decide +kernel
def mf:List ab:=[(0x5555,3,[1,2,3],false)]
def i6:List ab:=mf
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i7:A eE dG i6 :=
  (show A eE dG mf from an (al (m:=0x6420) iN oC (by decide +kernel)) (aU))
def l8:=(BC (JC 16 1 0x0))
def p5:=ac i6 l8
def md:Tabs:=((Index.flatten l8).map (aw true i6),[],[],[4,5,6,7,9,10,11,13,14,15],[0,1,2,3,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oL:ap true eE dG md :=
  ai (ad i7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kL:Cf eE dG l9 md 1 10 6 p5:=O gU oL (D _ _) (by decide +kernel)
def me:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mc:Lo eE dG 4:=by
  have f3:=S kL (nx:=B []) (nl:=0) (Z dG 2) rfl rfl
  have q3:L dG 3 me:=(f3 me (U 2 512 [0x0]) (by decide +kernel))
  exact X gU q3 (by decide +kernel)
def dH:=0xeeeeccf0eeeeccf0
def eF:List Nat:=[0,1,2,3,4]
def mh:List (Nat × Nat × Nat):=[(0,16,17),(1,8,10),(2,0,4),(3,2,10),(4,1,17)]
theorem i8:Bp dH eF mh:=by decide +kernel
def mk:List ab:=[(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],true),(0xff00ff,4,[0,1,2,4],false),(0x5555,3,[1,2,3],false)]
def i9:List ab:=mk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jc:A eF dH i9 :=
  (show A eF dH mk from an (al (m:=0x86420) oP sz (by decide +kernel)) (an (al (m:=0x86421) py s4 (by decide +kernel)) (an (al (m:=0x86042) gS lY (by decide +kernel)) (an (al (m:=0x86142) gT l5 (by decide +kernel)) (an (al (m:=0x80642) gU mc (by decide +kernel)) (an (al (m:=0x6420) iN oC (by decide +kernel)) (aU)))))))
def mg:=(BC (JC 64 6 0x828418008))
def p7:=ac i9 mg
def mi:Tabs:=((Index.flatten mg).map (aw true i9),[],[],[4,5,6,7,10,11,14,15,17,18,19,21,22,25,26,29],[0,1,2,3,8,9,12,13,16,20,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oM:ap true eF dH mi :=
  ai (ad jc (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kM:Cf eF dH mh mi 6 16 12 p7:=O i8 oM (D _ _) (by decide +kernel)
def mj:=F Wd 86 ((U 128 73 [0x518f0dbac]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem p6:Lo eF dH 6:=by
  have f5:=S kM (nx:=B []) (nl:=0) (Z dH 4) rfl rfl
  have q5:L dH 5 mj:=(f5 mj (U 8 170 [0x2c69a048]) (by decide +kernel))
  exact X i8 q5 (by decide +kernel)
def ee:=0x880c880c880c880c
def fQ:List Nat:=[0,1,2,3]
def mm:List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,2,6),(3,2,10)]
theorem jd:Bp ee fQ mm:=by decide +kernel
def je:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jf:A fQ ee je :=
  aU
def ml:=(BC [])
def p9:=ac je ml
def mn:Tabs:=((Index.flatten ml).map (aw true je),[],[],[2,3,11,15],[0,1,4,5,6,7,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oN:ap true fQ ee mn :=
  ai (ad jf (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kN:Cf fQ ee mm mn 0 4 12 p9:=O jd oN (D _ _) (by decide +kernel)
def mo:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem p8:Lo fQ ee 4:=by
  have f3:=S kN (nx:=B []) (nl:=0) (Z ee 2) rfl rfl
  have q3:L ee 3 mo:=(f3 mo (U 2 512 []) (by decide +kernel))
  exact X jd q3 (by decide +kernel)
def de:=0x9c9c9c9c9c9c9c9c
def fR:List Nat:=[0,1,2]
def mr:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4)]
theorem gV:Bp de fR mr:=by decide +kernel
def jg:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jh:A fR de jg :=
  aU
def mq:=(BC [])
def qa:=ac jg mq
def mu:Tabs:=((Index.flatten mq).map (aw true jg),[],[[]],[2,3,4,7],[0,1,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oO:ap true fR de mu :=
  ai (ad jh (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fj:Cf fR de mr mu 0 4 4 qa:=O gV oO (D _ _) (by decide +kernel)
def sy:bw:=K 19 0x78698 128 585 [0xc6686dd658af111d6]
def gW:=F Wd 86 ((U 64 85 [0xdd8]).take 2)
def qb:=(B gW)
def gX:=F Wd 86 (Y sy 102 128 [0x71c1a81d24ef])
def qc:=(B gX)
def mv:=F Wd 86 ((U 128 73 [0x10dbac]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mt:Lo fR de 4:=by
  have f1:=S fj (nx:=B []) (nl:=0) (Z de 0) rfl rfl
  have q1:L de 1 gW:=(f1 gW (U 2 512 []) (by decide +kernel))
  have e1:1 = gW.length:=by decide +kernel
  have f2:=S fj (nx:=qb) q1 e1 rfl
  have q2:L de 2 gX:=(f2 gX (U 2 512 [0x0]) (by decide +kernel))
  have e2:5 = gX.length:=by decide +kernel
  have f3:=S fj (nx:=qc) q2 e2 rfl
  have q3:L de 3 mv:=(f3 mv (U 8 170 [0x1423]) (by decide +kernel))
  exact X gV q3 (by decide +kernel)
def df:=0x6e6e6e6e6e6e6e6e
def fT:List Nat:=[0,1,2]
def mx:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem ji:Bp df fT mx:=by decide +kernel
def jj:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jk:A fT df jj :=
  aU
def mw:=(BC [])
def qk:=ac jj mw
def my:Tabs:=((Index.flatten mw).map (aw true jj),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oS:ap true fT df my :=
  ai (ad jk (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fk:Cf fT df mx my 0 5 3 qk:=O ji oS (D _ _) (by decide +kernel)
def sB:bw:=K 15 0x7914 128 585 [0x869918b6eb3356]
def gY:=F Wd 86 ((U 64 85 [0xde6]).take 2)
def ql:=(B gY)
def gZ:=F Wd 86 (Y sB 102 128 [0xb5863])
def qm:=(B gZ)
def mA:=F Wd 86 ((U 128 73 [0x10dbac]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qj:Lo fT df 4:=by
  have f1:=S fk (nx:=B []) (nl:=0) (Z df 0) rfl rfl
  have q1:L df 1 gY:=(f1 gY (U 2 512 []) (by decide +kernel))
  have e1:1 = gY.length:=by decide +kernel
  have f2:=S fk (nx:=ql) q1 e1 rfl
  have q2:L df 2 gZ:=(f2 gZ (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = gZ.length:=by decide +kernel
  have f3:=S fk (nx:=qm) q2 e2 rfl
  have q3:L df 3 mA:=(f3 mA (U 4 256 [0xb1]) (by decide +kernel))
  exact X ji q3 (by decide +kernel)
def dg:=0x1c1c1c1c1c1c1c1c
def fU:List Nat:=[0,1,2]
def mC:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4)]
theorem jl:Bp dg fU mC:=by decide +kernel
def jm:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jn:A fU dg jm :=
  aU
def mB:=(BC [])
def qo:=ac jm mB
def mD:Tabs:=((Index.flatten mB).map (aw true jm),[],[[]],[2,3,4],[0,1,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oT:ap true fU dg mD :=
  ai (ad jn (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fm:Cf fU dg mC mD 0 3 5 qo:=O jl oT (D _ _) (by decide +kernel)
def sC:bw:=K 21 0x1f2164 128 585 [0xb11981d5a1b7cd01f3a]
def g0:=F Wd 86 ((U 128 73 [0x437d59d37]).take 5)
def qp:=(B g0)
def g1:=F Wd 86 (Y sC 102 128 [0x1526cf6d76c7])
def qq:=(B g1)
def mE:=F Wd 86 ((U 128 73 [0x10dbac]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qn:Lo fU dg 4:=by
  have f1:=S fm (nx:=B []) (nl:=0) (Z dg 0) rfl rfl
  have q1:L dg 1 g0:=(f1 g0 (U 2 512 []) (by decide +kernel))
  have e1:2 = g0.length:=by decide +kernel
  have f2:=S fm (nx:=qp) q1 e1 rfl
  have q2:L dg 2 g1:=(f2 g1 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = g1.length:=by decide +kernel
  have f3:=S fm (nx:=qq) q2 e2 rfl
  have q3:L dg 3 mE:=(f3 mE (U 4 256 [0x63]) (by decide +kernel))
  exact X jl q3 (by decide +kernel)
def cr:=0x991c991c991c991c
def eG:List Nat:=[0,1,2,3]
def mG:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem g2:Bp cr eG mG:=by decide +kernel
def mK:List ab:=[(0x5555,4,[1,2,3],false),(0xcccc,3,[0,2,3],true),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],true),(0xff,4,[0,1,2],false)]
def jo:List ab:=mK
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jp:A eG cr jo :=
  (show A eG cr mK from an (al (m:=0x6420) kT qR (by decide +kernel)) (an (al (m:=0x6412) eA gR (by decide +kernel)) (an (al (m:=0x6042) gV mt (by decide +kernel)) (an (al (m:=0x6142) ji qj (by decide +kernel)) (an (al (m:=0x642) jl qn (by decide +kernel)) (aU))))))
def mF:=(BC (JC 64 11 0x11194665051218486204004605141))
def qr:=ac jo mF
def mI:Tabs:=((Index.flatten mF).map (aw true jo),[],[[]],[2,3,4,8,11,12,15],[0,1,5,6,7,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oU:ap true eG cr mI :=
  ai (ad jp (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dh:Cf eG cr mG mI 11 7 9 qr:=O g2 oU (D _ _) (by decide +kernel)
def oV:bw:=K 49 0x1d6992e499b18 128 585 [0x37ac52d4f6c78e028f6652910b42c359403e6b13a057]
def sD:bw:=K 23 0x7386a8 16 1024 [0xb217035698a4]
def g3:=F Wd 86 ((U 64 85 [0x37785]).take 3)
def qt:=(B g3)
def g4:=F Wd 86 (Y oV 102 128 [0x719eaf3ad2f3c433d21])
def qu:=(B g4)
def g5:=F Wd 86 (Y oV 102 128 [0x6ef1b66e265470bbe30bbc55ddd43bcbd6778e6a3a0bd664dddd69777886738dd05de90dddd03])
def qv:=(B g5)
def g6:=F Wd 86 (Y oV 102 128 [0x39484e9e2e25c8eaeeeb3bbd1377741])
def qw:=(B g6)
def mJ:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mH:Lo eG cr 7:=by
  have f2:=S dh (nx:=B []) (nl:=0) (Z cr 1) rfl rfl
  have q2:L cr 2 g3:=(f2 g3 (U 2 512 []) (by decide +kernel))
  have e2:1 = g3.length:=by decide +kernel
  have f3:=S dh (nx:=qt) q2 e2 rfl
  have q3:L cr 3 g4:=(f3 g4 (U 16 128 [0xb]) (by decide +kernel))
  have e3:4 = g4.length:=by decide +kernel
  have f4:=S dh (nx:=qu) q3 e3 rfl
  have q4:L cr 4 g5:=(f4 g5 (U 16 128 [0x77ed404e4118187d7c2999933a400bc02b77]) (by decide +kernel))
  have e4:16 = g5.length:=by decide +kernel
  have f5:=S dh (nx:=qv) q4 e4 rfl
  have q5:L cr 5 g6:=(f5 g6 (Y sD 11 32 [0x568c7100282bdd36f1c67c888a97eafdbc18db97c721e83b16dae9d36e3e9dba62fe78762dba000ecf9d8fecbf712493d27b21dc905037947620db3afebdbbfb,0x9276d87700d976515455a75c7]) (by decide +kernel))
  have e5:7 = g6.length:=by decide +kernel
  have f6:=S dh (nx:=qw) q5 e5 rfl
  have q6:L cr 6 mJ:=(f6 mJ (U 32 102 [0xac1c4a322e04194a3209e2188a2689c2]) (by decide +kernel))
  exact X g2 q6 (by decide +kernel)
def di:=0xa4a4a4a4a4a4a4a4
def fV:List Nat:=[0,1,2]
def mM:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,1,5)]
theorem jq:Bp di fV mM:=by decide +kernel
def jr:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem js:A fV di jr :=
  aU
def mL:=(BC [])
def qy:=ac jr mL
def mN:Tabs:=((Index.flatten mL).map (aw true jr),[],[[],[1,0,1]],[2,5,7],[0,1,3,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oW:ap true fV di mN :=
  ai (ad js (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fn:Cf fV di mM mN 0 3 5 qy:=O jq oW (D _ _) (by decide +kernel)
def sE:bw:=K 15 0x7914 128 585 [0x80dc68c590f356]
def g7:=F Wd 86 ((U 64 85 [0xb0d]).take 2)
def qz:=(B g7)
def g8:=F Wd 86 (Y sE 102 128 [0xde893])
def qA:=(B g8)
def mO:=F Wd 86 ((U 128 73 [0x10dbac]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qx:Lo fV di 4:=by
  have f1:=S fn (nx:=B []) (nl:=0) (Z di 0) rfl rfl
  have q1:L di 1 g7:=(f1 g7 (U 2 512 []) (by decide +kernel))
  have e1:1 = g7.length:=by decide +kernel
  have f2:=S fn (nx:=qz) q1 e1 rfl
  have q2:L di 2 g8:=(f2 g8 (U 2 512 [0x0]) (by decide +kernel))
  have e2:2 = g8.length:=by decide +kernel
  have f3:=S fn (nx:=qA) q2 e2 rfl
  have q3:L di 3 mO:=(f3 mO (U 4 256 [0x39]) (by decide +kernel))
  exact X jq q3 (by decide +kernel)
def dI:=0xa4f0a4f0a4f0a4f0
def eH:List Nat:=[0,1,2,3]
def mQ:List (Nat × Nat × Nat):=[(0,10,11),(1,8,10),(2,0,4),(3,2,10)]
theorem jt:Bp dI eH mQ:=by decide +kernel
def mT:List ab:=[(0x5555,4,[1,2,3],false)]
def ju:List ab:=mT
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jv:A eH dI ju :=
  (show A eH dI mT from an (al (m:=0x6420) k6 rB (by decide +kernel)) (aU))
def mP:=(BC (JC 16 5 0x4314012212110))
def qC:=ac ju mP
def mR:Tabs:=((Index.flatten mP).map (aw true ju),[],[],[4,5,6,7,10,13,15],[0,1,2,3,8,9,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oX:ap true eH dI mR :=
  ai (ad jv (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kP:Cf eH dI mQ mR 5 7 9 qC:=O jt oX (D _ _) (by decide +kernel)
def mS:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qB:Lo eH dI 5:=by
  have f4:=S kP (nx:=B []) (nl:=0) (Z dI 3) rfl rfl
  have q4:L dI 4 mS:=(f4 mS (U 8 170 [0x11a200000]) (by decide +kernel))
  exact X jt q4 (by decide +kernel)
def dJ:=0xa4a404f0a4a404f0
def eI:List Nat:=[0,1,2,3,4]
def mV:List (Nat × Nat × Nat):=[(0,10,11),(1,8,10),(2,0,4),(3,2,10),(4,2,18)]
theorem jw:Bp dJ eI mV:=by decide +kernel
def mY:List ab:=[(0xcccccccc,7,[0,2,3,4],false)]
def jx:List ab:=mY
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jy:A eI dJ jx :=
  (show A eI dJ mY from an (al (m:=0x86412) g2 mH (by decide +kernel)) (aU))
def mU:=(IC 16 (BC (JC 16 16 0x4416316216116014314214114012312212112016a16910)) (BC (JC 16 9 0x6b1681671661651641471461451)))
def qE:=ac jx mU
def mW:Tabs:=((Index.flatten mU).map (aw true jx),[],[],[4,5,6,7,10,18,21,23,26,29,31],[0,1,2,3,8,11,12,13,14,15,16,19,20,22,27,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oY:ap true eI dJ mW :=
  ai (ad jy (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kQ:Cf eI dJ mV mW 25 11 16 qE:=O jw oY (D _ _) (by decide +kernel)
def sF:bw:=K 51 0x7e4c9c993c4c8 32 819 [0x2939460f7358b525073148310738bdaa0]
def mX:=F Wd 86 ((U 128 73 [0x518f0dbac]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qD:Lo eI dJ 8:=by
  have f7:=S kQ (nx:=B []) (nl:=0) (Z dJ 6) rfl rfl
  have q7:L dJ 7 mX:=(f7 mX (Y sF 25 32 [0x1cb5b5aa621fdfbcfdd7000271fb6eb2f34e30fd740]) (by decide +kernel))
  exact X jw q7 (by decide +kernel)
def ef:=0xa2f0a2f0a2f0a2f0
def fW:List Nat:=[0,1,2,3]
def m5:List (Nat × Nat × Nat):=[(0,8,9),(1,9,11),(2,0,4),(3,1,9)]
theorem g9:Bp ef fW m5:=by decide +kernel
def jz:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jA:A fW ef jz :=
  aU
def mZ:=(BC [])
def qF:=ac jz mZ
def m7:Tabs:=((Index.flatten mZ).map (aw true jz),[],[],[4,5,6,7,9,13,15],[0,1,2,3,8,10,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oZ:ap true fW ef m7 :=
  ai (ad jA (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kR:Cf fW ef m5 m7 0 7 9 qF:=O g9 oZ (D _ _) (by decide +kernel)
def m8:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m6:Lo fW ef 4:=by
  have f3:=S kR (nx:=B []) (nl:=0) (Z ef 2) rfl rfl
  have q3:L ef 3 m8:=(f3 m8 (U 2 512 []) (by decide +kernel))
  exact X g9 q3 (by decide +kernel)
def cQ:=0xa2a200f0a2a200f0
def eJ:List Nat:=[0,1,2,3,4]
def na:List (Nat × Nat × Nat):=[(0,16,17),(1,17,19),(2,0,4),(3,4,12),(4,1,17)]
theorem jB:Bp cQ eJ na:=by decide +kernel
def ng:List ab:=[(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0x30303030,3,[0,3,4],true),(0xff00ff,4,[0,1,2,4],false)]
def jC:List ab:=ng
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jD:A eJ cQ jC :=
  (show A eJ cQ ng from an (al (m:=0x86421) pB s6 (by decide +kernel)) (an (al (m:=0x86402) iX pX (by decide +kernel)) (an (al (m:=0x86412) jd p8 (by decide +kernel)) (an (al (m:=0x64102) eA gR (by decide +kernel)) (an (al (m:=0x80642) g9 m6 (by decide +kernel)) (aU))))))
def m9:=(BC (JC 64 5 0x18808400))
def qH:=ac jC m9
def ne:Tabs:=((Index.flatten m9).map (aw true jC),[],[[]],[4,5,6,7,17,21,23,25,29,31],[0,1,2,3,9,12,13,14,15,16,19,20,22,24,27,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o0:ap true eJ cQ ne :=
  ai (ad jD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fp:Cf eJ cQ na ne 5 10 16 qH:=O jB o0 (D _ _) (by decide +kernel)
def sG:bw:=K 17 0x1ca64 128 585 [0x436f47356a51d62a]
def hA:=F Wd 86 ((U 128 73 [0xa50dbaa]).take 4)
def qI:=(B hA)
def hD:=F Wd 86 (Y sG 102 128 [0x75ee0d5d8])
def qJ:=(B hD)
def nf:=F Wd 86 ((U 128 73 [0x518f0dbac]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qG:Lo eJ cQ 6:=by
  have f3:=S fp (nx:=B []) (nl:=0) (Z cQ 2) rfl rfl
  have q3:L cQ 3 hA:=(f3 hA (U 2 512 []) (by decide +kernel))
  have e3:1 = hA.length:=by decide +kernel
  have f4:=S fp (nx:=qI) q3 e3 rfl
  have q4:L cQ 4 hD:=(f4 hD (U 8 170 [0x2d]) (by decide +kernel))
  have e4:2 = hD.length:=by decide +kernel
  have f5:=S fp (nx:=qJ) q4 e4 rfl
  have q5:L cQ 5 nf:=(f5 nf (U 8 170 [0x7a3291140]) (by decide +kernel))
  exact X jB q5 (by decide +kernel)
def dj:=0x4848484848484848
def fX:List Nat:=[0,1,2]
def ni:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6)]
theorem hF:Bp dj fX ni:=by decide +kernel
def jE:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jF:A fX dj jE :=
  aU
def nh:=(BC [])
def qK:=ac jE nh
def nm:Tabs:=((Index.flatten nh).map (aw true jE),[],[[],[1,0,1]],[3,6],[0,1,2,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o3:ap true fX dj nm :=
  ai (ad jF (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fq:Cf fX dj ni nm 0 2 6 qK:=O hF o3 (D _ _) (by decide +kernel)
def sH:bw:=K 17 0x1d264 128 585 [0x376652b435880666]
def hG:=F Wd 86 ((U 128 73 [0x334158a0c]).take 5)
def qL:=(B hG)
def hH:=F Wd 86 (Y sH 102 128 [0x27abf4])
def qM:=(B hH)
def nn:=F Wd 86 ((U 128 73 [0x10dbac]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nj:Lo fX dj 4:=by
  have f1:=S fq (nx:=B []) (nl:=0) (Z dj 0) rfl rfl
  have q1:L dj 1 hG:=(f1 hG (U 2 512 []) (by decide +kernel))
  have e1:2 = hG.length:=by decide +kernel
  have f2:=S fq (nx:=qL) q1 e1 rfl
  have q2:L dj 2 hH:=(f2 hH (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = hH.length:=by decide +kernel
  have f3:=S fq (nx:=qM) q2 e2 rfl
  have q3:L dj 3 nn:=(f3 nn (U 4 256 [0x39]) (by decide +kernel))
  exact X hF q3 (by decide +kernel)
def dK:=0xb7f0b7f0b7f0b7f0
def eK:List Nat:=[0,1,2,3]
def nq:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem jG:Bp dK eK nq:=by decide +kernel
def nt:List ab:=[(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],true)]
def jH:List ab:=nt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jI:A eK dK jH :=
  (show A eK dK nt from an (al (m:=0x6420) po sU (by decide +kernel)) (an (al (m:=0x6412) gV mt (by decide +kernel)) (an (al (m:=0x1642) hF nj (by decide +kernel)) (aU))))
def np:=(BC (JC 32 3 0x4100))
def qO:=ac jH np
def nr:Tabs:=((Index.flatten np).map (aw true jH),[],[],[4,5,6,7,8,9,10,12,13,15],[0,1,2,3,11,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o4:ap true eK dK nr :=
  ai (ad jI (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kS:Cf eK dK nq nr 3 10 6 qO:=O jG o4 (D _ _) (by decide +kernel)
def ns:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qN:Lo eK dK 6:=by
  have f5:=S kS (nx:=B []) (nl:=0) (Z dK 4) rfl rfl
  have q5:L dK 5 ns:=(f5 ns (U 4 256 [0xaa5595580000400]) (by decide +kernel))
  exact X jG q5 (by decide +kernel)
def dL:=0xb7b737f0b7b737f0
def eL:List Nat:=[0,1,2,3,4]
def nw:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8),(4,0,16)]
theorem jK:Bp dL eL nw:=by decide +kernel
def nA:List ab:=[(0xcccccccc,7,[0,2,3,4],false)]
def jL:List ab:=nA
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jM:A eL dL jL :=
  (show A eL dL nA from an (al (m:=0x86412) g2 mH (by decide +kernel)) (aU))
def nu:=(IC 16 (BC (JC 16 16 0x4416316216116014314214114012312212112016a16910)) (BC (JC 16 9 0x6b1681671661651641471461451)))
def qW:=ac jL nu
def ny:Tabs:=((Index.flatten nu).map (aw true jL),[],[],[4,5,6,7,8,9,10,12,13,16,17,18,20,23,26,31],[0,1,2,3,11,14,15,19,22,27,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o6:ap true eL dL ny :=
  ai (ad jM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kX:Cf eL dL nw ny 25 16 11 qW:=O jK o6 (D _ _) (by decide +kernel)
def sL:bw:=K 51 0x7e4c9c993c4c8 32 819 [0x2939460f7358b525073148310738bdaa0]
def nz:=F Wd 86 ((U 128 73 [0x518f0dbac]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qV:Lo eL dL 8:=by
  have f7:=S kX (nx:=B []) (nl:=0) (Z dL 6) rfl rfl
  have q7:L dL 7 nz:=(f7 nz (Y sL 25 32 [0x72d6d6a9887f7ef3f75c00271fb6eb2f34e30fd740]) (by decide +kernel))
  exact X jK q7 (by decide +kernel)
def eg:=0x7272727272727272
def fY:List Nat:=[0,1,2]
def nC:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4)]
theorem jN:Bp eg fY nC:=by decide +kernel
def jO:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jP:A fY eg jO :=
  aU
def nB:=(BC [])
def qY:=ac jO nB
def nD:Tabs:=((Index.flatten nB).map (aw true jO),[],[],[1,4,5,6],[0,2,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o7:ap true fY eg nD :=
  ai (ad jP (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kY:Cf fY eg nC nD 0 4 4 qY:=O jN o7 (D _ _) (by decide +kernel)
def nE:=F Wd 86 ((U 128 73 [0x10dbac]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qX:Lo fY eg 3:=by
  have f2:=S kY (nx:=B []) (nl:=0) (Z eg 1) rfl rfl
  have q2:L eg 2 nE:=(f2 nE (U 2 512 []) (by decide +kernel))
  exact X jN q2 (by decide +kernel)
def eh:=0x7200720072007200
def fZ:List Nat:=[0,1,2,3]
def nG:List (Nat × Nat × Nat):=[(0,8,9),(1,9,11),(2,8,12),(3,1,9)]
theorem hJ:Bp eh fZ nG:=by decide +kernel
def jQ:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jR:A fZ eh jQ :=
  aU
def nF:=(BC [])
def qZ:=ac jQ nF
def nI:Tabs:=((Index.flatten nF).map (aw true jQ),[],[],[9,12,13,14],[0,1,2,3,4,5,6,7,8,10,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o8:ap true fZ eh nI :=
  ai (ad jR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kZ:Cf fZ eh nG nI 0 4 12 qZ:=O hJ o8 (D _ _) (by decide +kernel)
def nJ:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nH:Lo fZ eh 4:=by
  have f3:=S kZ (nx:=B []) (nl:=0) (Z eh 2) rfl rfl
  have q3:L eh 3 nJ:=(f3 nJ (U 2 512 []) (by decide +kernel))
  exact X hJ q3 (by decide +kernel)
def ei:=0x7270727072707270
def f0:List Nat:=[0,1,2,3]
def nL:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,1,9)]
theorem jS:Bp ei f0 nL:=by decide +kernel
def jT:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jU:A f0 ei jT :=
  aU
def nK:=(BC [])
def ra:=ac jT nK
def nM:Tabs:=((Index.flatten nK).map (aw true jT),[],[],[4,5,6,9,12,13,14],[0,1,2,3,7,8,10,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o9:ap true f0 ei nM :=
  ai (ad jU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k0:Cf f0 ei nL nM 0 7 9 ra:=O jS o9 (D _ _) (by decide +kernel)
def nN:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem q0:Lo f0 ei 4:=by
  have f3:=S k0 (nx:=B []) (nl:=0) (Z ei 2) rfl rfl
  have q3:L ei 3 nN:=(f3 nN (U 2 512 []) (by decide +kernel))
  exact X jS q3 (by decide +kernel)
def dk:=0x7272700072727000
def eM:List Nat:=[0,1,2,3,4]
def nP:List (Nat × Nat × Nat):=[(0,14,15),(1,13,15),(2,8,12),(3,4,12),(4,1,17)]
theorem jV:Bp dk eM nP:=by decide +kernel
def nU:List ab:=[(0x33333333,4,[0,2,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],false)]
def jW:List ab:=nU
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jX:A eM dk jW :=
  (show A eM dk nU from an (al (m:=0x86402) gS lY (by decide +kernel)) (an (al (m:=0x80642) hJ nH (by decide +kernel)) (an (al (m:=0x81642) jS q0 (by decide +kernel)) (aU))))
def nO:=(BC (JC 32 3 0x4100))
def rc:=ac jW nO
def nQ:Tabs:=((Index.flatten nO).map (aw true jW),[],[[]],[12,13,14,17,20,21,22,25,28,29,30],[1,4,5,6,8,9,10,15,16,18,19,23,24,26,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc:ap true eM dk nQ :=
  ai (ad jX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hK:Cf eM dk nP nQ 3 11 16 rc:=O jV pc (D _ _) (by decide +kernel)
def hL:=F Wd 86 ((U 128 73 [0x518f0d60e]).take 5)
def rd:=(B hL)
def nS:=F Wd 86 ((U 128 73 [0x518f0dbac]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rb:Lo eM dk 6:=by
  have f4:=S hK (nx:=B []) (nl:=0) (Z dk 3) rfl rfl
  have q4:L dk 4 hL:=(f4 hL (U 2 512 []) (by decide +kernel))
  have e4:1 = hL.length:=by decide +kernel
  have f5:=S hK (nx:=rd) q4 e4 rfl
  have q5:L dk 5 nS:=(f5 nS (U 4 256 [0x69c]) (by decide +kernel))
  exact X jV q5 (by decide +kernel)
def dM:=0x4545cf004545cf00
def eN:List Nat:=[0,1,2,3,4]
def nW:List (Nat × Nat × Nat):=[(0,16,17),(1,12,14),(2,8,12),(3,0,8),(4,0,16)]
theorem jY:Bp dM eN nW:=by decide +kernel
def nZ:List ab:=[(0x33333333,4,[0,2,3,4],false)]
def jZ:List ab:=nZ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j0:A eN dM jZ :=
  (show A eN dM nZ from an (al (m:=0x86402) gT l5 (by decide +kernel)) (aU))
def nV:=(BC (JC 16 1 0x0))
def rf:=ac jZ nV
def nX:Tabs:=((Index.flatten nV).map (aw true jZ),[],[],[8,9,10,11,14,15,16,18,22,24,26,30],[0,1,2,3,6,7,12,13,17,19,20,23,25,27,28,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pd:ap true eN dM nX :=
  ai (ad j0 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k3:Cf eN dM nW nX 1 12 16 rf:=O jY pd (D _ _) (by decide +kernel)
def nY:=F Wd 86 ((U 128 73 [0x518f0dbac]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem re:Lo eN dM 5:=by
  have f4:=S k3 (nx:=B []) (nl:=0) (Z dM 3) rfl rfl
  have q4:L dM 4 nY:=(f4 nY (U 2 512 [0x0]) (by decide +kernel))
  exact X jY q4 (by decide +kernel)
def cR:=0xba72ba72ba72ba72
def eO:List Nat:=[0,1,2,3]
def n6:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
theorem ga:Bp cR eO n6:=by decide +kernel
def n9:List ab:=[(0xcccc,4,[0,2,3],false),(0xf0f0,4,[0,1,3],true),(0xff,3,[0,1,2],false)]
def j2:List ab:=n9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j3:A eO cR j2 :=
  (show A eO cR n9 from an (al (m:=0x6412) jq qx (by decide +kernel)) (an (al (m:=0x6142) hF nj (by decide +kernel)) (an (al (m:=0x642) jN qX (by decide +kernel)) (aU))))
def n5:=(BC (JC 32 5 0x104008c2421))
def rg:=ac j2 n5
def n7:Tabs:=((Index.flatten n5).map (aw true j2),[],[[]],[1,4,5,6,9,11,12,13,15],[0,2,3,7,8,10,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pe:ap true eO cR n7 :=
  ai (ad j3 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fs:Cf eO cR n6 n7 5 9 7 rg:=O ga pe (D _ _) (by decide +kernel)
def rh:bw:=K 23 0x739164 128 585 [0x6eb2136300e1c7ad9abce]
def hO:=F Wd 86 (Y rh 102 128 [0xddf116b])
def ri:=(B hO)
def hR:=F Wd 86 (Y rh 102 128 [0x108f79775c8f65])
def rj:=(B hR)
def n8:=F Wd 86 ((U 128 73 [0x8f0dbac]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j1:Lo eO cR 6:=by
  have f3:=S fs (nx:=B []) (nl:=0) (Z cR 2) rfl rfl
  have q3:L cR 3 hO:=(f3 hO (U 2 512 []) (by decide +kernel))
  have e3:2 = hO.length:=by decide +kernel
  have f4:=S fs (nx:=ri) q3 e3 rfl
  have q4:L cR 4 hR:=(f4 hR (U 8 170 [0x5490f3]) (by decide +kernel))
  have e4:3 = hR.length:=by decide +kernel
  have f5:=S fs (nx:=rj) q4 e4 rfl
  have q5:L cR 5 n8:=(f5 n8 (U 8 170 [0x6db4924924a5f336db492]) (by decide +kernel))
  exact X ga q5 (by decide +kernel)
def cw:=0xba72ff00ba72ff00
def eP:List Nat:=[0,1,2,3,4]
def ob:List (Nat × Nat × Nat):=[(0,16,17),(1,17,19),(2,16,20),(3,0,8),(4,1,17)]
theorem j4:Bp cw eP ob:=by decide +kernel
def oe:List ab:=[(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff0000,6,[0,1,2,3],false)]
def j5:List ab:=oe
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j6:A eP cw j5 :=
  (show A eP cw oe from an (al (m:=0x86420) lg rZ (by decide +kernel)) (an (al (m:=0x86402) gU mc (by decide +kernel)) (an (al (m:=0x86412) jt qB (by decide +kernel)) (an (al (m:=0x86042) g9 m6 (by decide +kernel)) (an (al (m:=0x86142) jG qN (by decide +kernel)) (an (al (m:=0x80642) hJ nH (by decide +kernel)) (an (al (m:=0x18642) ga j1 (by decide +kernel)) (aU))))))))
def oa:=(IC 16 (BC (JC 64 16 0xa0840047851a1458512143850a14185021238486120860)) (BC (JC 64 16 0x66c51918a64ca1900264c58f18461c900184418a1d06261c50f123458c08f1)))
def rl:=ac j5 oa
def oc:Tabs:=((Index.flatten oa).map (aw true j5),[],[[]],[8,9,10,11,12,13,14,15,17,20,21,22,25,27,28,31],[0,1,2,3,4,5,6,7,16,18,19,23,24,26,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pf:ap true eP cw oc :=
  ai (ad j6 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dZ:Cf eP cw ob oc 32 16 15 rl:=O j4 pf (D _ _) (by decide +kernel)
def pg:bw:=K 55 0x7f14387e4c9c90 128 585 [0xb9ac4eb52e1c7ae62b3794fddb664c111b284c91068b5651]
def rm:bw:=K 65 0x1f9c1cd0f23b219c8 64 682 [0xa0c179c7604886162d95174cf1cd14918409f38031b695411]
def hS:=F Wd 86 (Y pg 102 128 [0x23bc7a33b928c8cd51a6b6])
def rq:=(B hS)
def hU:=F Wd 86 (Y pg 102 128 [0x13f377c6ef8f49e5edcf746e464a0f65f1999f195cba32a7354bdbaaca328b28ca6ff])
def rr:=(B hU)
def hV:=F Wd 86 (Y pg 102 128 [0x4bdb9e8dccc946e50e5194d51b95d946e57f])
def rs:=(B hV)
def od:=F Wd 86 ((U 128 73 [0x518f0dbac]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rk:Lo eP cw 8:=by
  have f4:=S dZ (nx:=B []) (nl:=0) (Z cw 3) rfl rfl
  have q4:L cw 4 hS:=(f4 hS (U 32 102 [0x1c]) (by decide +kernel))
  have e4:4 = hS.length:=by decide +kernel
  have f5:=S dZ (nx:=rq) q4 e4 rfl
  have q5:L cw 5 hU:=(f5 hU (U 64 85 [0x120175d96593976596175a14a381305775d39e75d71c75d4a2321]) (by decide +kernel))
  have e5:12 = hU.length:=by decide +kernel
  have f6:=S dZ (nx:=rr) q5 e5 rfl
  have q6:L cw 6 hV:=(f6 hV (Y rm 32 64 [0x4cdd81dd95ccccccd249248ccccce47ee67ee3775def6cf9084152113efbefa4a88012d1adc5fd9fef432a94fe94a55547ffd2981ff154809d95ff6fdb1433ba,0x1a0144b3cd373b9a51627515a5e871a52d36d492e79c6f9ce28aaf00e15ac2ed8ed9b6ff1e72576f5eb1553a358c631895a91ac019328dd8d1551e6d33333333]) (by decide +kernel))
  have e6:6 = hV.length:=by decide +kernel
  have f7:=S dZ (nx:=rs) q6 e6 rfl
  have q7:L cw 7 od:=(f7 od (Y rm 32 64 [0x2001b6c36db00000b03ac8fb6c000046ea57513edb685d2a]) (by decide +kernel))
  exact X j4 q7 (by decide +kernel)
def dN:=0xba723070ba723070
def eQ:List Nat:=[0,1,2,3,4]
def oh:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,6,14),(4,1,17)]
theorem j7:Bp dN eQ oh:=by decide +kernel
def ok:List ab:=[(0xffff0000,6,[0,1,2,3],false)]
def j8:List ab:=ok
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j9:A eQ dN j8 :=
  (show A eQ dN ok from an (al (m:=0x18642) ga j1 (by decide +kernel)) (aU))
def og:=(IC 16 (BC (JC 16 16 0x4416316216116014314214114012312212112016616410)) (BC (JC 16 9 0x6b16a1691681671651471461451)))
def ru:=ac j8 og
def oi:Tabs:=((Index.flatten og).map (aw true j8),[],[],[4,5,6,12,13,17,20,21,22,25,27,28,29,31],[0,1,2,7,8,9,11,14,15,16,18,19,23,24,26,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ph:ap true eQ dN oi :=
  ai (ad j9 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k4:Cf eQ dN oh oi 25 14 16 ru:=O j7 ph (D _ _) (by decide +kernel)
def oj:=F Wd 86 ((U 128 73 [0x518f0dbac]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rt:Lo eQ dN 7:=by
  have f6:=S k4 (nx:=B []) (nl:=0) (Z dN 5) rfl rfl
  have q6:L dN 6 oj:=(f6 oj (U 32 102 [0xc5ed500000a08530865183c00000007358b5250731483]) (by decide +kernel))
  exact X j7 q6 (by decide +kernel)
def dO:=0x3070ff003070ff00
def eR:List Nat:=[0,1,2,3,4]
def om:List (Nat × Nat × Nat):=[(0,22,23),(1,21,23),(2,16,20),(3,0,8),(4,4,20)]
theorem kc:Bp dO eR om:=by decide +kernel
def os:List ab:=[(0x55555555,5,[1,2,3,4],false)]
def kf:List ab:=os
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kg:A eR dO kf :=
  (show A eR dO os from an (al (m:=0x86420) lg rZ (by decide +kernel)) (aU))
def ol:=(BC (JC 16 7 0x6716416316012312010))
def rx:=ac kf ol
def oo:Tabs:=((Index.flatten ol).map (aw true kf),[],[],[8,9,10,11,12,13,14,15,20,21,22,28,29],[0,1,2,3,4,5,6,7,16,17,18,23,24,25,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pi:ap true eR dO oo :=
  ai (ad kg (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k5:Cf eR dO om oo 7 13 16 rx:=O kc pi (D _ _) (by decide +kernel)
def oq:=F Wd 86 ((U 128 73 [0x518f0dbac]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rv:Lo eR dO 6:=by
  have f5:=S k5 (nx:=B []) (nl:=0) (Z dO 4) rfl rfl
  have q5:L dO 5 oq:=(f5 oq (U 8 170 [0x358d1000000]) (by decide +kernel))
  exact X kc q5 (by decide +kernel)
def bS:=0xba72ba723070ff00
def ej:List Nat:=[0,1,2,3,4,5]
def ou:List (Nat × Nat × Nat):=[(0,22,23),(1,21,23),(2,16,20),(3,0,8),(4,4,20),(5,1,33)]
theorem ki:Bp bS ej ou:=by decide +kernel
def ox:List ab:=[(0x5555555555555555,6,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4,5],false),(0x3333333333333333,6,[0,2,3,4,5],false),(0xcccccccccccccccc,8,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false),(0xf0f0f0f0f0f0f0f0,8,[0,1,3,4,5],false),(0xff00ff00ff00ff,6,[0,1,2,4,5],false),(0xff00ff00ff00ff00,5,[0,1,2,4,5],true)]
def oy:List ab:=[(0xffff0000ffff,8,[0,1,2,3,5],false),(0xffff0000ffff0000,7,[0,1,2,3,5],false),(0xffffffff,6,[0,1,2,3,4],false),(0xffff00000000,6,[0,1,2,3],false)]
def kj:List ab:=(ox ++ oy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kk:A ej bS kj :=
  (lz (show A ej bS ox from an (al (m:=0xa86420) pv sZ (by decide +kernel)) (an (al (m:=0xa86421) iU pU (by decide +kernel)) (an (al (m:=0xa86402) i8 p6 (by decide +kernel)) (an (al (m:=0xa86412) jw qD (by decide +kernel)) (an (al (m:=0xa86042) jB qG (by decide +kernel)) (an (al (m:=0xa86142) jK qV (by decide +kernel)) (an (al (m:=0xa80642) jV rb (by decide +kernel)) (an (al (m:=0xa81642) jY re (by decide +kernel)) (aU))))))))) (show A ej bS oy from an (al (m:=0xa08642) j4 rk (by decide +kernel)) (an (al (m:=0xa18642) j7 rt (by decide +kernel)) (an (al (m:=0xa8642) kc rv (by decide +kernel)) (an (al (m:=0x108642) ga j1 (by decide +kernel)) (aU))))))
def ot:=(IC 112 (IC 48 (IC 16 (BC (JC 32 16 0x88cc1e60b303980ca1e50b283940cc7663730d985ca3651738)) (IC 16 (BC (JC 128 16 0xa660951a86348c3305a61620533042421242990150051166628cc499)) (BC (JC 128 16 0xa0c1063901555304a468d348b1a690235545305aaa60848c25053201a40531c806a358c681)))) (IC 32 (IC 16 (BC (JC 128 16 0x82128285048c0209a618221054c6a02a8d403521824a1c69a8d52811a690a34d3059)) (BC (JC 128 16 0x41805506826a0186155404242805548c34a918615220a286134d004a0105530d1a6808485006a9a01120c01a))) (IC 16 (BC (JC 128 16 0xa44154c501098602541b0c28d12c3010a3601146c0128d4004811a0a1186d404180430044818a001)) (BC (JC 128 16 0x4183348506a90a0cd31414252831aa9864c6a0aa8d4134c3663904d46b9a461951a40c90634d38))))) (IC 64 (IC 32 (IC 16 (BC (JC 128 16 0x8d4234c5250a355315980423506c50a0d09510315a424284469a0e15341a282030684698a8c1c1)) (BC (JC 128 16 0x8e43351a86aa350cd31c9438d54c7658e0c721aaaa639514c76aa98e12301a6433486a63908d46a12a))) (IC 16 (BC (JC 128 16 0xab833560826aae00d56c042a2893541126aa601554c01aa6803500a5aa891b55a6a828b0069188d3402a)) (BC (JC 128 16 0xa683551b00aa3600d4049808d55011a6a0a34d41a31a6a9300d50a0118d41231a816ab5668c6ac518d55402a)))) (IC 32 (IC 16 (BC (JC 128 16 0x814634d56609aad5541aab242355b070a8e24d50c49aa9835553066a180d541c2a6833506a481aad22c19a)) (BC (JC 128 16 0xa6885564d50a214d9231a8d463446e48d0d0231aa26a84868c690118d51a31aa16a85428c6a8918d41b542))) (IC 16 (BC (JC 128 16 0xaa8c854d106a9a32146418e463560d50a390c446aab26a95151aaa3621558231a8a4635108c6a3d12d4321)) (BC (JC 128 9 0x47c1a98635551f0a298d3459a8b534d1f0a198d345aa))))))
def rG:=ac kj ot
def ov:Tabs:=((Index.flatten ot).map (aw true kj),[],[[]],[8,9,10,11,14,15,20,21,22,28,33,38,49,54,59,63],[0,1,4,5,6,16,17,23,25,30,31,39,40,46,55,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pk:ap true ej bS ov :=
  ai (ad kk (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cH:Cf ej bS ou ov 233 16 16 rG:=O ki pk (D _ _) (by decide +kernel)
def kl:bw:=K 111 0x79e364e4c9793271277931a2d324 128 585 [0x6f59b169d626cc911a2c172e1ab36292ba3284478a12182010166a2f8f4e1ae509d29f376a497ccaea884274d192a0e8ac]
def sQ:bw:=K 467 0x7e9c54b2c7957264a9c7f264e4c9e4c9c993c9939327c98c9c993fc46d0c54f64e463c647e4dc993c4c9f264e463c8cb27e263ad0c7592e4c9e48 256 512 [0x84168527cd2318a69c1496821a724adfb20a09dd44d9d8d4d2d1cac8c419e3e6e2543313bfbcbbb9b8b1a9a4a09e9b9a948f88817b7774625e5c534d4b46412d170d0c06d6d5d3d0c9c6c5b09f9d927d786f6e6d6a6559564e42e5e1a18a7a5251453f343130290403a8a57360ae0122e7c0cf3b15952f20af706cbdba8d7f676458376b5f3925c1cc909150211ee9e0deb32449a28b8676483e2a281c11c7c3a38e8c87807e79696863615d38352c2b1f755b3602e4be97831b0e0b08c2b7b6ac9998e8dcad892e07265510dbdad705cb4c120f43b5abaa7c93665a574f473d3c32ce71401db4a73a]
def sR:bw:=K 473 0x1fd2744f84b5c991e92fc99393279327264f264e4c9fc98c9c993c46b44f326e4c993b0f24c7ee4c8f89939327c894f13c98c9ead14cd91f9326470 512 455 [0x164289d9a230c299389641068e44a6fac814090cb7488d96c351a4d16532188e30db99c4541984d7ebc5dae570b154a91409e4da69288f44204f6773a188bc5c299349646208b42e0d06019acd569b4192c662ac13e9d491f4f06f371b4d4652c9589c4272b85428a3d148a2451f8d062301481006a8529ce0a605700444e76033c7695100555e70360bd7aba469fcce642c0de0c6b2f8e44ac166241d291280843ce06f2cc490424a8916863b1207c2a14050381163b0d468e4621d007e3c9a4d063309747035160ac3e752d8d804e45f25d060e0582184b75b2b13298743715a891701c4c550836db4d702b2c98120790d6aab551f126662d15c9e471e8f064ce389003a3a5a29d0800]
def sP:Index (Nat × Nat):=PX 64 3 4096 170 [0x6dbbef514]
def hX:=F Wd 86 (Y kl 102 128 [0x34ddf85bd5ea58cf50743b])
def rH:=(B hX)
def hY:=F Wd 86 (Y kl 102 128 [0x359a92fc3d37797f3abdee74dde458cf46f7bf1b997da2783310cc95d0ede8dfc4e37a6ef6ba6ef8c637a343b9d66f163c9cd0ef2e1b981de4c3])
def rI:=(B hY)
def h6:=F Wd 86 (Y kl 102 128 [0xbd377be665ef633d1be0d9ccbe359e8df189cc6efa27a37853398dde84f59afeba37c0f5997fd84e8df0ed3328a5332f8d699943b999442c9cca3211b997a902,0x68def7332ffb0])
def rJ:=(B h6)
def h7:=F Wd 86 (Y kl 102 128 [0x1b6732f836732f805b9978527a37bc2b3997c62732f844e65e14ce65e109ccbe146f44b199afeb32f8189997c0d332f8769997c12c9ccbc246f46f789997bc902,0x345b2c66acb18abbdaccacbf9997bdcccbd8b0e6377be757bc0cf46f78])
def rK:=(B h7)
def h8:=F Wd 86 (Y kl 102 128 [0x344b18dd43328afbc3997bc0ce65ef16ce65ef049ccbde159ccbde346e65f193997bc02])
def rL:=(B h8)
def ow:=F Wd 86 ((U 128 73 [0x29d18f0dbac]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rF:Lo ej bS 10:=by
  have f4:=S cH (nx:=B []) (nl:=0) (Z bS 3) rfl rfl
  have q4:L bS 4 hX:=(f4 hX (U 2 512 []) (by decide +kernel))
  have e4:3 = hX.length:=by decide +kernel
  have f5:=S cH (nx:=rH) q4 e4 rfl
  have q5:L bS 5 hY:=(f5 hY (U 256 64 [0x585555555859585858555757575656584a4a49494848e9eaebbee9]) (by decide +kernel))
  have e5:15 = hY.length:=by decide +kernel
  have f6:=S cH (nx:=rI) q5 e5 rfl
  have q6:L bS 6 h6:=(f6 h6 (U 256 64 [0xf0c91515c1c195959595849594840202939391919290919195959595d095d1d0cfcf020293939191cccc7171717178786c6c77767676737175756f7374731672,0x3ddad995d8d7d79595eb64d7d7ced7d695d6d5d51ef7a3a013eccbbd95959595952626b102029393919195957575b0af9191bc13eaece9ca91be93939191c9f1,0x1e2920444444474c4c144b4747f247463b3b45253e3e18221f1f1c1c21211f1f20201f1f1d1d1a1a1d1e1d1d1d443f434314423f413b3b403c3f163d3d3e3d3d,0xf24850505016503c40858887878686878787871e1a2b2a050595959595bdbda2a1191913130000272d2c2c28282c2c20202021ef202c2c1e1e1a1e2b2a051e05,0x959595a3a2a11919131300005d5d205e5d5d5b595d5d5b5bf55b58eeedf6f45c205b20202020204a4af54a554a4a5555524a5454535252524e50495050495150,0x496563635555646463631d1a1e1d1d1d63635b57f54a575b625bf35b61]) (by decide +kernel))
  have e6:20 = h6.length:=by decide +kernel
  have f7:=S cH (nx:=rJ) q6 e6 rfl
  have q7:L bS 7 h7:=(f7 h7 (G 260 sP (Y sR 233 512 [0x25b9daba3dd473a42cd9b21699d962663874735858673387358fbfdc73fbfdfeecef4b7868d1cd037da19c867339d29fba3eff779626cd416f40b81602c05a1e,0x72c3870e1c386a014029fe7c7c7c79f1d4514ff0ffc3870e1c387ffffffe3432c5dce120b92a2e2af3848552a954aa2ee773961d75d76c5d75d170b8aa55e716,0x17725a77269a669b4ff2ee7befa1a6cd116dda6ae737397ba6e3b53731f1f1f5c7c7f7975f6a63e3e3e3c3d61c3870e1c3870f1e1c3f70e1c3864c9e3e3e3e3e5,0x14032023b9dc228baeb916ec4eca134d36cecc23a1cf55dcee3e7f67650e50410f211fbefbeb4da62369b4fd42e202311d4d01041188d808ee0996e5cc78ee5c,0xd4ea6821ea16fb7b4d0104b7dbd85bd0132a0863c6820eb4d4d09a69aa7531cb43df6ddba16beaa90e50e5f6941e0941dcef4f57abd5d9d9776ceca18f6767d,0xec6c2e7eae77efacacdb9e29371b8dde5e56ef2f2b81ae7a25badc228baeb917e534de58ee79795c047e4dd6eb74f9fe5e486ca1710e6df6ff6dfefbed4ea76f,0x4dddacbb5976bb3bd262f1498ec6c3c93eec523f2209b1b0c363d13df437a1abb17ed8baefd648feacacacacec4cea4fab332cccb2b2b3e86b885c439e79f79,0x91e79e79128e08c183061e86b10c1ac664c993184c981a64c993264c993264c60c183060c3d0c1bdb14aa56c664c993183060c18307927d1e623c7860c631f1b,0x41777777d5dddfde5d7d917777777723a91224489122448bb912244891264ddddddddf2e522448912246ffa77dd3bfcceeeeeef3bbdf9afe477f922022440479,0x726b932132793264c864c993264c993265d693264c99781d5eab264c99326478179a413264c993266a0540a8b39f264c93e4fffffff33fcc993264c99aaaaaa,0x7bfbf2e5efefefefdbf76ddbb76eddbb76f7eddbef6eddbb4107bfbfbfbde07cdbb76eddbb7ffffe3ffff9fbfbfbe7eff3cf312f6ffdbb76eddbb7cf3c7b264,0x4993183060cf5ebd7af5ebd7af5ebd7a781d5ef43060c183063c0bd520faf5ebd7af4bfd35ee9afdc4e3060c9c673cf38f9e7d03d03d7a5ebd7af07bfbfbde89,0x27e7e7e843e42850a142850a13f42850a1420827e7e7e7ef03ede42850a142850f3cf23f9e673f3f3f9cfcfcc7f233f710810a1021e509f3e7cf823060cd460c,0x1d72ba73d758ebaaaae9ceab55aad575cae573aed8bb59dd76baab5557162cae275ab0f1f5ab0e1d7c25beac6cd9b6f9beccecb33347563f3f3f7b24fcff2e53f,0x755ab56ad5ab56ad6cb56bb92b56ad5ad6a53420a6d9b366cd9b21d2929a10535ab56ad5ab5a034068a73b66cda76dffffffeb7fad5ab56ad5ad210d34d424cb,0x70e1c387861c3870e1c3a44693870e1c387046911a4c3870e1c385bfa6ddd36fa49f870e13f0e79e71f3ce1061c20c3ce16e86eddb366dab66c4c9b66cd9b2d,0x5d3a74e9d3a757ee9d3a74e908210bfbfbfbf74821074e9d3ae79e47f3ccf7f7f7f3dfcf9a7e473d074074074ea7a27cfe1c386bc381327c3870e1875c3870e1,0x3f68cc2a150a8541df6fb3aebaed8ba0e070542bf62c5bedaba3ddccdd7b243374d9b3619866f448e1db2cb070384cddbfbfbf7c26feff2e5bfbfbfbf755f3a,0x512244891224489151a232323232b76dd75d7d25d768e8e8e8e8e8d12244891229ae993aebaebaa45229148a47649249249249396eba0a9183bed1983ac41c15,0xaf3a39e0f0f83c1e28f3130f898987ca513131313078de6f0314b781a1ef6f3d5359bd59d66f34ce1e9c4e0c8c8c8ca8e8e8e8cca8e8e8e8e8d1224488c9122,0x13b3ba3468d1a3468d1a38e8d1a34740680d3fce76767739de9ff4d28ffa3468d1a3449933b3b3b3bdcf1e3dce8d1a3468d1fffffff7c3e1f49a3be28e8b76de,0x18b8e2c58b17ffffe3ffff9ff7efd3fe29c4a2a2ff8b162c58b15087143e52e3fbf7efdfbf210e25366e3162c58b162a10514514767677a9d9de9aee64f733b3b,0x7bee491870f1a3468d1a3468d1a3468c08d1811a313277777777679e3c679f3cf3cc68d1a3468dfbf7e7e27f7ec6d9ce367fbf7efd16722c58b162c58b17f45,0x1af9c6e55b956e58f1b939396b6564d505902cacacacacac9c9aad53cb2fb97e210e4e56565777777addddc63cf53ceeeeeeeec3fa61dd30fccf7777773dd87,0x19c99bcdef30bd74b48df5f38f4abd2af4b1e3d2d2d2d54948de0520292929292929691bcdf5eb2ca2cb074b494949abab0b7bb1cbcb9daad59c9a385eae4e4d5,0x11e3eb562759d4cc9d4efc138dff337fcd2a4ecad3bf195b11d623ac7e26b23b2b95ca93a9d4eacebe934776b66759db1749c4ecae54dfaf0b7bb1c6cb9cde6f,0x20df9d38b16a756])) (by decide +kernel))
  have e7:27 = h7.length:=by decide +kernel
  have f8:=S cH (nx:=rK) q7 e7 rfl
  have q8:L bS 8 h8:=(f8 h8 (Y sQ 233 512 [0x6ddbb76eddbb76ccdb7486f7bdefe7cf9f3e7caaf7bdef73264c993266ddbb76eddbadef78f7bdebf3e7cf9f35f98af732653329993266ddbfedff6eddb32f7,0x178063931dd135d14515d1aea698df8df8c33b424bbc24f9f3e5d41f3e5ea830af3e7cf932183264c993264c99f264cbd3264c99b618b76eddbb76eddbf36eddb,0x1969cb4d3972e5cb7f044a89f89ffe2082097a82a0adeb45143c43450f5d29d3a55145140ce861861861861a818618618619d8174e9dc1a28a2853d7aa186186,0x65cb792e5bd972e5cb12a208208208208f0410410410410410496256b5abc78f1e29ebd54b972e5cb96208208209c2955d6f1e3c7899e55e56f334ad6001975,0x29d3a74e9d3bb76eddbb77500011c00057b366cd9b2bd865eefa0a70274d3a69a74e9d3bb77fbbfddbb771000f1e3cabc79552ab5529e3c78f25d65cb972e5cb,0x1cb286300366cd8f70ecd8a5295b366cd89e434e9d3a74e9d3a7d89d3a93a74e9ddc86eddbb76eddbb77b1dbb76eddbb76eddbb769dd82e0becd9b362af7002f7,0x72f7956f7002f70a142850a140e90dc00bfbf7efdfbf796596596495ef5d6142850a982802d615400020210000f90fb07b4fda69fbf7efdbe039032ff2fffcb2,0x6f3d39e9a73e7cf9ef4099733f33ffcc30c32ddee14285a850b5ad6a142850beebefdfbf7efdfbf617dfb7607dfbf7ef2ae5965965965905cb2cb2cb2cb2cb2,0x67ac9f3d53e7cf9e6406618618618618b0c30c30c30c30c30c9e65ef7bac58b165ef7baaf79f3e7cf9f3cc30c30c32b7bde3def7ad62c58b1656b1ddeef60cf,0x14924b2bdebaf9f3e7cd373bf3af9aaf7bc0837bddea1cf7ce9e74d3cf9f3e779852ba5fa5ffe9249248c77bac58b1f6158b14a52962c58b27c073e7cf9f3e7cf,0xf3ad6b5e7cf9f3cf5cf9f3e7cf9f3e7e79f3bb839f3e7ce95524924924924b9a49249249249249259d2bdef7adefcf9f3e7cf9def77e86f7cf9f3e7cf9d2492,0xa6bd35ebd7f15e38e38e38e38b9c71c71c7fc3ac2ae38ff8ff8e38e38e38e385fc56b5adcb972e294a501575015752f5ebd7af5fc71c71c71cf9f3e6fc0d79f3,0xbb00017baaf752a54a952a628a28a28ae5cb95b9714a52aaa55cb972e08a5575dcb972e26b8ab95dc7394a5f55ebd7af5ebd7afb8bd7a97af5ebd35ef20a97af,0x1b7753c852a54a952a54a9daa5352a54a6a54a952f54a952a62e44514514514516d8bf8bf8a28bf89fe10451451451451451451298800b81fa1beddbb76edda0,0x54514514514514514519a8993264c993563c78efc0d5ee175060617d859b366cd9b3514514514dbb76c0c3b768011c0005415eddbb76edaf6bd57215b76eddb7,0xd60c75a64c993563c7ab366cd9a666ce3b366cd9b378859b366cd451451328a47514]) (by decide +kernel))
  have e8:10 = h8.length:=by decide +kernel
  have f9:=S cH (nx:=rL) q8 e8 rfl
  have q9:L bS 9 ow:=(f9 ow (U 256 64 [0x1313131313131313191313ea13131313001a00000000000000001900000000000000000000001300ed1a1aef19191919ece9f1ee131313131313000000000000,0x191919f21919eb1a1af019191919131a]) (by decide +kernel))
  exact X ki q9 (by decide +kernel)

def raw:Nat:=13435005638001360640
def wit:Circuit:=⟨[⟨.or,[3,0]⟩,⟨.and,[6,1]⟩,⟨.and,[5,0]⟩,⟨.not,[7]⟩,⟨.or,[5,4]⟩,⟨.and,[10,9]⟩,⟨.and,[11,2]⟩,⟨.or,[12,8]⟩,⟨.or,[11,3]⟩,⟨.not,[10]⟩,⟨.or,[15,13]⟩,⟨.and,[16,14]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (lC raw) 12 :=
  ⟨wit,legal,by decide,gm legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (lC raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dy (T:=raw) (Tp:=bS) (V:=12) (p0:=8) (p1:=24) (p2:=28) (p3:=30)
    (by decide +kernel) (by decide +kernel) ki rF h hlt
end PEqualNP.Outside.V_meta_129031__k12

theorem PEqualNP.Outside.V_meta_129031__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13435005638001360640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13435005638001360640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129031__k12.upper, PEqualNP.Outside.V_meta_129031__k12.lower⟩
