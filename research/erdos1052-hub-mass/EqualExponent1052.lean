import PureRecipient1052
import SmallPrimitiveMatching1052
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! Distinct small prime bases cannot send the same prime exponent to one pure prime-power recipient. -/
namespace SharedRecipient1052
open PrimitiveSmooth1052

private theorem cyclicPowerList {G : Type*} [Group G] [Fintype G] [IsCyclic G]
    {x y : G} {m : ℕ} (pos : 0 < m) (ord : orderOf x=m) (root : y^m=1) :
    ∃i < m,x^i=y := by
  classical
  let T := Finset.univ.filter (fun z : G=>z^m=1)
  let U := (Finset.range m).image (fun i : ℕ=>x^i)
  have inc : U⊆T := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [←pow_mul,mul_comm,pow_mul,←ord,pow_orderOf_eq_one,one_pow]
  have inj : Set.InjOn (fun i : ℕ=>x^i) (Finset.range m) := by
    intro i hi j hj
    apply pow_injOn_Iio_orderOf
    · simpa [ord] using hi
    · simpa [ord] using hj
  have uc : U.card=m := (Finset.card_image_of_injOn inj).trans (Finset.card_range _)
  have tc : T.card ≤ m := IsCyclic.card_pow_eq_one_le pos
  have eq : U=T := Finset.eq_of_subset_of_card_le inc (tc.trans_eq uc.symm)
  have mem : y∈U := eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,root⟩
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp mem
  exact ⟨i,Finset.mem_range.mp hi,he⟩

theorem smallSigned {M x y : ℕ} (xp : 0<x) (small : x+y<M)
    (signed : (x:ZMod M)=y ∨ (x:ZMod M)= -(y:ZMod M)) : x=y := by
  rcases signed with same|neg
  · have eq := (ZMod.natCast_eq_natCast_iff ..).mp same
    change x%M=y%M at eq
    simpa only [Nat.mod_eq_of_lt (by omega : x<M),Nat.mod_eq_of_lt (by omega : y<M)] using eq
  · have zero : ((x+y:ℕ):ZMod M)=0 := by push_cast; rw [neg,neg_add_cancel]
    have dv := (ZMod.natCast_eq_zero_iff ..).mp zero
    exact False.elim ((Nat.not_le.mpr small) (Nat.le_of_dvd (by omega) dv))

private theorem lengthBound (p : ℕ) (hp : 3≤p) (t : ℕ) : 5+t≤p^(2+t) := by
  induction t with
  | zero => simp only [add_zero,pow_two]; nlinarith [Nat.mul_le_mul hp hp]
  | succ t ih =>
    change 5+t+1 ≤ p^((2+t)+1)
    rw [pow_succ]
    have positive := Nat.mul_le_mul ih hp
    nlinarith only [positive]

/-- In the modulus (p^l+1)/(p+1), only p among small prime bases is a signed power of p. -/
theorem signedRootUnique {M p q l : ℕ} (pp : p.Prime) (qp : q.Prime) (p3 : 3≤p)
    (len : 5≤l) (short : q<l) (iden : M*(p+1)=p^l+1)
    (minus : (p:ZMod M)^l = -1)
    (power : ∃i<2*l,(p:ZMod M)^i=q) : q=p := by
  have sizes : l≤p^(l-3) := by
    have h:=lengthBound p p3 (l-5)
    rwa [show 5+(l-5)=l by omega,show 2+(l-5)=l-3 by omega] at h
  have lo : p*q ≤ p^(l-2) := by
    have le := Nat.mul_le_mul_left p (short.le.trans sizes)
    rwa [show l-2=(l-3)+1 by omega,pow_succ,mul_comm (p^(l-3)) p]
  have gap : 2*p^(l-2) < M := by
    have eq : p^l=p^(l-2)*p^2 := by rw [←pow_add,show l-2+2=l by omega]
    have hp : 2*(p+1)≤p^2 := by nlinarith [Nat.mul_le_mul p3 (by omega : p-2≥1),Nat.sub_add_cancel (by omega : 2≤p)]
    have le := Nat.mul_le_mul_left (p^(l-2)) hp
    rw [eq] at iden
    by_contra! bad
    have bd := Nat.mul_le_mul_right (p+1) bad
    nlinarith only [le,iden,bd]
  obtain ⟨i,hi,eq⟩ := power
  have repr : ∃j<l,(q:ZMod M)=(p:ZMod M)^j ∨ (q:ZMod M)= -((p:ZMod M)^j) := by
    by_cases h : i<l
    · exact ⟨i,h,Or.inl eq.symm⟩
    · refine ⟨i-l,by omega,Or.inr ?_⟩
      rw [←eq]
      nth_rw 1 [show i=l+(i-l) by omega]
      rw [pow_add,minus,neg_one_mul]
  obtain ⟨j,jl,sign⟩ := repr
  have smallq : q≤p^(l-2) := (Nat.le_mul_of_pos_left q pp.pos).trans lo
  by_cases jj : j≤l-2
  · have small := Nat.pow_le_pow_right pp.pos jj
    have same : q=p^j := smallSigned (M:=M) qp.pos (by omega) (by simpa only [Nat.cast_pow] using sign)
    exact (Nat.prime_dvd_prime_iff_eq qp pp).mp (qp.dvd_of_dvd_pow (show q∣p^j by rw [←same]))
  · have j1 : j+1=l := by omega
    have final : ((q*p:ℕ):ZMod M)=1 ∨ ((q*p:ℕ):ZMod M)= -1 := by
      push_cast
      rcases sign with h|h
      · right; rw [h,←pow_succ,j1,minus]
      · left; rw [h,neg_mul,←pow_succ,j1,minus,neg_neg]
    have s : q*p+1<M := by rw [mul_comm q p]; have := pow_pos pp.pos (l-2); omega
    have one : q*p=1 := smallSigned (Nat.mul_pos qp.pos pp.pos) s (by simpa only [Nat.cast_one] using final)
    have ge := Nat.le_mul_of_pos_right q pp.pos
    have := qp.one_lt
    omega

theorem primePowerList {r p q l k : ℕ} (rp : r.Prime) (r2 : r≠2) (kp : 0<k)
    (lp : 0<l) (ord : orderOf (p:ZMod r)=2*l)
    (pd : r^k∣p^l+1) (qd : r^k∣q^l+1) :
    ∃i<2*l,(p:ZMod (r^k))^i=q := by
  let M := r^k
  let : NeZero M := ⟨(pow_pos rp.pos k).ne'⟩
  let : IsCyclic (ZMod M)ˣ := ZMod.isCyclic_units_of_prime_pow r rp r2 k
  have rm : r∣M := dvd_pow_self _ kp.ne'
  have cop (z : ℕ) (div : M∣z^l+1) : z.Coprime M := by
    have nr : ¬r∣z := fun d=>rp.not_dvd_one ((Nat.dvd_add_right (d.trans (dvd_pow_self z lp.ne'))).mp (rm.trans div))
    exact ((rp.coprime_iff_not_dvd.mpr nr).symm).pow_right k
  let x := ZMod.unitOfCoprime p (cop p pd)
  let y := ZMod.unitOfCoprime q (cop q qd)
  have root (z : ℕ) (d : M∣z^l+1) : (z:ZMod M)^l = -1 := by
    have h := (ZMod.natCast_eq_zero_iff ..).mpr d
    change ((z^l+1:ℕ):ZMod M)=0 at h
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have whole (z : ℕ) (d : M∣z^l+1) : (ZMod.unitOfCoprime z (cop z d))^(2*l)=1 := by
    apply Units.ext
    push_cast
    rw [ZMod.coe_unitOfCoprime,mul_comm,pow_mul,root z d]
    norm_num
  have down := orderOf_map_dvd ((ZMod.castHom rm (ZMod r)).toMonoidHom) (p:ZMod M)
  change orderOf ((ZMod.castHom rm (ZMod r)) (p:ZMod M)) ∣ orderOf (p:ZMod M) at down
  rw [map_natCast,ord] at down
  have lift : orderOf x=2*l := by
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (whole p pd))
    simpa only [x,←orderOf_units,ZMod.coe_unitOfCoprime] using down
  obtain ⟨i,hi,h⟩ := cyclicPowerList (x:=x) (y:=y) (Nat.mul_pos (by decide) lp) lift (whole q qd)
  exact ⟨i,hi,by simpa only [x,y,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime] using congrArg Units.val h⟩

theorem equalIndexPure {p q l r k : ℕ} (pp : p.Prime) (qp : q.Prime) (p3 : 3≤p)
    (lp : l.Prime) (ph : p+1<l) (qh : q<l) (rp : r.Prime)
    (pure : primitiveValue p l=r^k) (next : r^k∣q^l+1) : q=p := by
  have lo : l≠2 := by omega
  have iden := primeExponentIdentity (p:=p) lp lo
  rw [pure] at iden
  have kp : 0<k := by
    by_contra! z
    have once := reverseOnce pp lp lo
    simp [pure,show k=0 by omega] at once
  have dv : r∣primitiveValue p l := pure ▸ dvd_pow_self r kp.ne'
  have non := primeExponentNoIndex pp lp ph rp dv
  have r2 : r≠2 := fun e=>non (e ▸ dvd_mul_right 2 l)
  have ord := OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4.cyclo_order rp
    (mul_ne_zero (by decide : (2:ℕ)≠0) lp.ne_zero) dv
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ rp).mpr (Or.inr non)] at ord
  have pd : r^k∣p^l+1 := ⟨p+1,iden.symm⟩
  have minus : (p:ZMod (r^k))^l = -1 := by
    have h := (ZMod.natCast_eq_zero_iff ..).mpr pd
    change ((p^l+1:ℕ):ZMod (r^k))=0 at h
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  exact signedRootUnique pp qp p3 (by omega) qh iden minus (primePowerList rp r2 kp lp.pos ord pd next)

/-- Exponents under a common full-order recipient are distinct prime divisors of its half predecessor. -/
theorem distinctSourceExponents {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r∈n.primeFactors.erase 2) (P : Finset ℕ) (ps : P⊆repeatedSources n)
    (high : ∀p∈P,(n.factorization p).Prime ∧ p+1<n.factorization p)
    (closed : ∀p∈P,∀q,fullEdge n p q → q=r) :
    Set.InjOn (fun p=>n.factorization p) (P:Set ℕ) ∧
    (∏p∈P,n.factorization p) ∣ (r-1)/2 := by
  classical
  have rp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
  have loc := primeExponentBudget hn P {r} ps high (fun p hp q h => Finset.mem_singleton.mpr (closed p hp q h))
  rw [Finset.singleton_inter_of_mem hr,Finset.prod_singleton] at loc
  have pure (p : ℕ) (hp : p∈P) : ∃k, primitiveValue p (n.factorization p)=r^k := by
    obtain ⟨k,_,h⟩ := (Nat.dvd_prime_pow rp).mp ((Finset.dvd_prod_of_mem _ hp).trans loc)
    exact ⟨k,h⟩
  have pp (p : ℕ) (hp : p∈P) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (ps hp)).1
  have three (p : ℕ) (hp : p∈P) : 3≤p := by
    have := (pp p hp).two_le
    have := (Finset.mem_filter.mp (ps hp)).2.1
    omega
  have uniq (p q k j : ℕ) (hp : p∈P) (hq : q∈P) (eq : n.factorization p=n.factorization q)
      (first : primitiveValue p (n.factorization p)=r^k) (second : primitiveValue q (n.factorization q)=r^j)
      (kj : k≤j) : q=p := by
    have lq := (high q hq).2
    have vv := valueDvd (pp q hq).one_lt (high q hq).1.pos
    rw [second,←eq] at vv
    exact equalIndexPure (pp p hp) (pp q hq) (three p hp) (high p hp).1 (high p hp).2
      (by omega) rp first ((pow_dvd_pow r kj).trans vv)
  have inj : Set.InjOn (fun p=>n.factorization p) (P:Set ℕ) := by
    intro p hp q hq eq
    obtain ⟨k,first⟩ := pure p hp
    obtain ⟨j,second⟩ := pure q hq
    rcases le_total k j with h|h
    · exact (uniq p q k j hp hq eq first second h).symm
    · exact uniq q p j k hq hp eq.symm second first h
  let L := P.image (fun p=>n.factorization p)
  have sub : L⊆((r-1)/2).primeFactors := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨q,edge⟩ := hasFullEdge hn (ps hp)
    obtain rfl := closed p hp q edge
    let : Fact q.Prime := ⟨rp⟩
    have nr : ¬q∣p := fun d=>rp.not_dvd_one ((Nat.dvd_add_right (d.trans (dvd_pow_self _ (high p hp).1.ne_zero))).mp edge.2.2.1)
    have nz : (p:ZMod q)≠0 := fun z=>nr ((ZMod.natCast_eq_zero_iff ..).mp z)
    have div := ZMod.orderOf_dvd_card_sub_one nz
    rw [edge.2.2.2] at div
    obtain ⟨t,ht⟩ := div
    have eqv : (q-1)/2=n.factorization p*t := by rw [ht,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    exact Nat.mem_primeFactors.mpr ⟨(high p hp).1,eqv ▸ dvd_mul_right _ _,by have := (Finset.mem_erase.mp hr).1; have:=rp.two_le; omega⟩
  have all := (Finset.prod_dvd_prod_of_subset L _ id sub).trans (Nat.prod_primeFactors_dvd _)
  simpa only [L,Finset.prod_image inj,id_eq] using And.intro inj all

#print axioms distinctSourceExponents
#print axioms equalIndexPure
#print axioms signedRootUnique
end SharedRecipient1052
