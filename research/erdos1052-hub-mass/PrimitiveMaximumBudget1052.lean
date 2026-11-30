import PrimitiveRadicalWindow1052
import SmoothPrimitiveRank1052
import OddSupplierCapacity1052

/-! The total size of the primitive cyclotomic values for a group of sources
is limited by the prime powers at the recipients, with one index factor
allowed per source for an imprimitive prime. -/
namespace PrimitiveSmooth1052
open Polynomial
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4 (other_index_prime exceptional_once double_cyclo_dvd)
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

noncomputable def primitiveValue (p e : ℕ) := (eval (p:ℤ) (cyclotomic (2*e) ℤ)).natAbs

theorem valueDvd {p e : ℕ} (pp : 1<p) (ep : 0<e) : primitiveValue p e∣p^e+1 :=
  double_cyclo_dvd ep pp

theorem valuePos {p e : ℕ} (pp : 1<p) (ep : 0<e) : 0<primitiveValue p e :=
  Nat.pos_of_dvd_of_pos (valueDvd pp ep) (Nat.succ_pos _)

theorem imprimitiveOnce {p e r : ℕ} (pp:p.Prime) (p2:p≠2) (e2:2≤e) (rp:r.Prime)
    (ix:r∣2*e) : (primitiveValue p e).factorization r≤1 := by
  by_cases dv:r∣primitiveValue p e
  · by_cases r2:r=2
    · subst r
      have even : Even e := by
        by_contra neg
        have od := Nat.not_even_iff_odd.mp neg
        obtain ⟨l,lp,ld⟩:=Nat.exists_prime_and_dvd (by omega : e≠1)
        have l2 : l≠2 := fun h=>od.not_two_dvd_nat (h ▸ ld)
        have bad:=other_index_prime Nat.prime_two lp l2 (by positivity : 2*e≠0)
          (pp.odd_of_ne_two p2).not_two_dvd_nat dv (ld.trans (dvd_mul_left e 2))
        exact (Nat.not_lt.mpr lp.two_le) bad
      obtain ⟨k,hk⟩:=even
      have not4 : ¬4∣p^e+1 := by
        intro h
        have z:((p^e+1:ℕ):ZMod 4)=0 := (ZMod.natCast_eq_zero_iff ..).mpr h
        rw [hk,pow_add] at z
        push_cast at z
        have sq : ∀u : ZMod 4,u*u+1≠0 := by decide
        exact sq _ z
      have no : ¬2^2∣primitiveValue p e := fun h=>not4 (h.trans (valueDvd pp.one_lt (by omega)))
      have h:=mt (Nat.prime_two.pow_dvd_iff_le_factorization (valuePos pp.one_lt (by omega)).ne').mpr no
      omega
    · exact exceptional_once pp.one_lt (by positivity : 0<2*e) rp (rp.odd_of_ne_two r2) ix dv
  · rw [Nat.factorization_eq_zero_of_not_dvd dv]
    exact Nat.zero_le _


def indexLargest (N : ℕ) := N.primeFactors.sup id

theorem largestMem {N : ℕ} (non : N.primeFactors.Nonempty) : indexLargest N∈N.primeFactors := by
  obtain ⟨l,lm,m⟩:=N.primeFactors.exists_max_image id non
  have eq : indexLargest N=l := le_antisymm (Finset.sup_le (fun q hq=>m q hq)) (Finset.le_sup (f:=id) lm)
  exact eq ▸ lm

theorem maxImprimitive {p e r : ℕ} (pp:p.Prime) (e2:2≤e) (rp:r.Prime)
    (ix:r∣2*e) (dv:r∣primitiveValue p e) : r=indexLargest (2*e) := by
  have nz : 2*e≠0 := by positivity
  have sup := dv.trans (valueDvd pp.one_lt (by omega))
  have no:¬r∣p := fun h=>rp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self _ (by omega : e≠0)))).mp sup)
  apply le_antisymm (Finset.le_sup (f:=id) (Nat.mem_primeFactors.mpr ⟨rp,ix,nz⟩))
  apply Finset.sup_le
  intro q hq
  by_cases eq:q=r
  · exact eq.le
  · exact (other_index_prime rp (Nat.prime_of_mem_primeFactors hq) eq nz no dv (Nat.dvd_of_mem_primeFactors hq)).le

theorem primitiveMaxBudget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (P E : Finset ℕ)
    (ps:P⊆repeatedSources n) (closed : ∀p∈P,∀r,fullEdge n p r → r∈E) :
    (∏p∈P,primitiveValue p (n.factorization p)) ∣
      (∏p∈P,indexLargest (2*n.factorization p))*(∏r∈E∩(n.primeFactors.erase 2),r^(n.factorization r)) := by
  classical
  let T:=E∩(n.primeFactors.erase 2)
  let f (p : ℕ):=primitiveValue p (n.factorization p)
  let W:=∏p∈P,f p
  let I:=∏p∈P,indexLargest (2*n.factorization p)
  let Z:=∏r∈T,r^(n.factorization r)
  have data' (p : ℕ) (hp:p∈P) : p∈n.primeFactors ∧ p.Prime ∧ p≠2 ∧ 2≤n.factorization p := by
    obtain ⟨mem,p2,er⟩:=Finset.mem_filter.mp (ps hp)
    have pp:=Nat.prime_of_mem_primeFactors mem
    have ep:=pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    exact ⟨mem,pp,p2,by omega⟩
  have fp (p : ℕ) (hp:p∈P) : 0<f p := valuePos (data' p hp).2.1.one_lt (by have:=(data' p hp).2.2.2; omega)
  have ip (p : ℕ) (hp:p∈P) : 0< indexLargest (2*n.factorization p) := by
    have h:=(data' p hp).2.2.2
    have hm : 2∈(2*n.factorization p).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right ..,by positivity⟩
    exact lt_of_lt_of_le (by decide : 0<2) (Finset.le_sup (f:=id) hm)
  have wp : 0<W := Finset.prod_pos fp
  have iz : 0<I := Finset.prod_pos ip
  have zp : 0<Z := Finset.prod_pos (fun r hr=>pow_pos (Nat.prime_of_mem_primeFactors
    (Finset.mem_erase.mp (Finset.mem_inter.mp hr).2).2).pos _)
  change W∣I*Z
  rw [←Nat.factorization_le_iff_dvd wp.ne' (Nat.mul_pos iz zp).ne']
  intro r
  rw [Nat.factorization_mul iz.ne' zp.ne',Finsupp.add_apply]
  by_cases rp:r.Prime
  · by_cases rt:r∈T
    · obtain ⟨_,r2,rn⟩:=show r∈E ∧ r≠2 ∧ r∈n.primeFactors from
        ⟨(Finset.mem_inter.mp rt).1,Finset.mem_erase.mp (Finset.mem_inter.mp rt).2⟩
      have y : W.factorization r ≤ n.factorization r := by
        dsimp only [W]
        rw [Nat.factorization_prod_apply (fun p hp=>(fp p hp).ne'),←Forest1052.oddCapacity hn rp r2]
        apply (Finset.sum_le_sum (g:=fun p=>(p^n.factorization p+1).factorization r) (fun p hp=>?_)).trans
          (Finset.sum_le_sum_of_subset (show P⊆n.primeFactors from fun p hp=>(data' p hp).1))
        have d:=(data' p hp)
        exact (Nat.factorization_le_iff_dvd (fp p hp).ne' (Nat.succ_ne_zero _)).mpr (valueDvd d.2.1.one_lt (by omega)) r
      have hz : r^(n.factorization r)∣Z := Finset.dvd_prod_of_mem (fun x=>x^(n.factorization x)) rt
      have b:=(rp.pow_dvd_iff_le_factorization zp.ne').mp hz
      omega
    · have point (p : ℕ) (hp:p∈P) : (f p).factorization r≤(indexLargest (2*n.factorization p)).factorization r := by
        by_cases dv:r∣f p
        · obtain ⟨pm,pp,p2,pe⟩:=data' p hp
          have ix : r∣2*n.factorization p := by
            by_contra nd
            have r2 : r≠2 := fun h=>nd (h ▸ dvd_mul_right ..)
            have suc:=dv.trans (valueDvd pp.one_lt (by omega : 0<n.factorization p))
            have cc:=Forest1052.oddCapacity hn rp r2
            have pos : 0<(p^n.factorization p+1).factorization r := rp.factorization_pos_of_dvd (Nat.succ_ne_zero _) suc
            have w:=(Finset.single_le_sum (f:=fun a : ℕ=>(a^n.factorization a+1).factorization r) (fun _ _=>Nat.zero_le _) pm)
            rw [cc] at w
            have rn : r∈n.primeFactors := by
              rw [←Nat.support_factorization,Finsupp.mem_support_iff]
              exact (pos.trans_le w).ne'
            have ord:=OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4.cyclo_order rp (by omega : 2*n.factorization p≠0) dv
            rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ rp).mpr (Or.inr nd)] at ord
            exact rt (Finset.mem_inter.mpr ⟨closed p hp r ⟨rn,r2,suc,ord⟩,Finset.mem_erase.mpr ⟨r2,rn⟩⟩)
          have m:=maxImprimitive pp pe rp ix dv
          rw [←m,rp.factorization_self]
          exact imprimitiveOnce pp p2 pe rp ix
        · rw [Nat.factorization_eq_zero_of_not_dvd dv]
          exact Nat.zero_le _
      have y : W.factorization r≤I.factorization r := by
        dsimp only [W,I]
        rw [Nat.factorization_prod_apply (fun p hp=>(fp p hp).ne'),Nat.factorization_prod_apply (fun p hp=>(ip p hp).ne')]
        exact Finset.sum_le_sum point
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ rp]
    exact Nat.zero_le _


theorem sqLeFourTwo (r : ℕ) : r^2≤4*2^(r-1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    by_cases low:r≤2
    · interval_cases r <;> decide
    · have h : (r+1)^2≤2*r^2 := by nlinarith only [show 3≤r by omega,Nat.zero_le ((r-3)*(r-3)),Nat.mul_le_mul_left r (show 3≤r by omega)]
      have eq : r-1+1=r := by omega
      calc
        (r+1)^2 ≤ 2*r^2 := h
        _ ≤ 2*(4*2^(r-1)) := Nat.mul_le_mul_left _ ih
        _ = 4*2^((r+1)-1) := by simp only [Nat.add_sub_cancel]; nth_rw 2 [←eq]; rw [pow_succ]; ring

theorem indexCost {p e : ℕ} (p3 : 3≤p) (ep : 0<e) :
    (indexLargest (2*e))^2≤4*(p-1)^(2*e).totient := by
  let N:=2*e
  have nz : N≠0 := by dsimp [N]; positivity
  have two : 2∈N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right ..,nz⟩
  have mem:=largestMem ⟨2,two⟩
  have pr:=Nat.prime_of_mem_primeFactors mem
  have dv:=Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors mem)
  rw [Nat.totient_prime pr] at dv
  have low:=Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero nz)) dv
  have powers : 2^(indexLargest N-1)≤(p-1)^N.totient :=
    (Nat.pow_le_pow_right (by decide : 0<2) low).trans (Nat.pow_le_pow_left (by omega) _)
  exact (sqLeFourTwo (indexLargest N)).trans (Nat.mul_le_mul_left 4 powers)

theorem primitiveGrowth {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (P E : Finset ℕ)
    (ps:P⊆repeatedSources n) (closed : ∀p∈P,∀r,fullEdge n p r → r∈E) :
    (∏p∈P,(p-1)^(2*n.factorization p).totient) ≤
      4^P.card*(∏r∈E∩(n.primeFactors.erase 2),r^n.factorization r)^2 := by
  classical
  let T:=E∩(n.primeFactors.erase 2)
  let Z:=∏r∈T,r^n.factorization r
  let D:=∏p∈P,(p-1)^(2*n.factorization p).totient
  let I:=∏p∈P,indexLargest (2*n.factorization p)
  let W:=∏p∈P,primitiveValue p (n.factorization p)
  have facts (p : ℕ) (hp:p∈P) : 3≤p ∧ 2≤n.factorization p := by
    obtain ⟨pm,p2,ep⟩:=Finset.mem_filter.mp (ps hp)
    have pr:=Nat.prime_of_mem_primeFactors pm
    have m:=pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    have:=pr.two_le
    omega
  have atp (p : ℕ) (hp:p∈P) : 0<(p-1)^(2*n.factorization p).totient := by
    have:=(facts p hp).1
    exact pow_pos (by omega) _
  have dp : 0<D := Finset.prod_pos atp
  have iz : 0<I*Z := mul_pos (Finset.prod_pos (s:=P) (fun p hp=>by
    have e:=(facts p hp).2
    have m : 2∈(2*n.factorization p).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right ..,by positivity⟩
    exact lt_of_lt_of_le (by decide : 0<2) (Finset.le_sup (f:=id) m)))
    (Finset.prod_pos (s:=T) (fun r hr=>pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_inter.mp hr).2).2).pos _))
  have eq : W∣I*Z := primitiveMaxBudget hn P E ps closed
  have dw : D≤W := Finset.prod_le_prod' (fun p hp=>by
    have h:=facts p hp
    exact (sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=p) (show 1<2*n.factorization p by omega) (by omega)).le)
  have top : I^2≤4^P.card*D := by
    dsimp only [I,D]
    rw [←Finset.prod_pow]
    have b:=Finset.prod_le_prod' (s:=P) (fun p hp=>indexCost (facts p hp).1 (show 0<n.factorization p by have:=(facts p hp).2; omega))
    simpa only [Finset.prod_mul_distrib,Finset.prod_const] using b
  have base:=dw.trans (Nat.le_of_dvd iz eq)
  have combined:=Nat.pow_le_pow_left base 2
  rw [mul_pow] at combined
  have fin:=combined.trans (Nat.mul_le_mul_right (Z^2) top)
  change D≤4^P.card*Z^2
  apply Nat.le_of_mul_le_mul_left (a:=D) _ dp
  calc D*D=D^2 := by ring
       _ ≤ 4^P.card*D*Z^2 := fin
       _ = D*(4^P.card*Z^2) := by ring

#print axioms primitiveMaxBudget
#print axioms primitiveGrowth
end PrimitiveSmooth1052
