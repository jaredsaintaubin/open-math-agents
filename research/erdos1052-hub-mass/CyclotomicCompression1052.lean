import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! If every prime factor of an index lies below M, remove repeated prime factors
from it while preserving the value of its cyclotomic polynomial at a power.
Keeping index 4 for pure powers of 2 avoids a linear polynomial. -/
namespace PrimitiveSmooth1052
open Polynomial
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4 (cyclo_order double_cyclo_dvd)

def indexBound (M : ℕ) : ℕ := max 4 (∏q∈Nat.primesLE M,q)

theorem compressIndex (M N : ℕ) (hi : 3≤N) (smooth : N.primeFactors⊆Nat.primesLE M) :
    ∃j k : ℕ,3≤j ∧ j≤ indexBound M ∧ 0<k ∧
      ∀x : ℤ,eval x (cyclotomic N ℤ)=eval (x^k) (cyclotomic j ℤ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases low : N≤ indexBound M
    · exact ⟨N,1,hi,low,by decide,fun _=>by simp⟩
    have big : 4<N := lt_of_le_of_lt (le_max_left ..) (lt_of_not_ge low)
    have nonsq : ¬Squarefree N := by
      intro sq
      apply low
      apply le_trans _ (le_max_right ..)
      rw [←Nat.prod_primeFactors_of_squarefree sq]
      exact Finset.prod_le_prod_of_subset_of_one_le smooth (fun _ _=>Nat.zero_le _)
        (fun q hq _=>(Nat.mem_primesLE.mp hq).2.one_lt.le)
    rw [Nat.squarefree_iff_prime_squarefree] at nonsq
    push Not at nonsq
    obtain ⟨q,qp,div⟩:=nonsq
    obtain ⟨t,ht⟩:=div
    let u:=q*t
    have ut : u*q=N := by dsimp [u]; rw [ht]; ring
    have up : 0<u := by
      have pos : 0<u*q := by rw [ut]; omega
      by_contra! bad
      have zero : u=0 := by omega
      simp only [zero,zero_mul,lt_self_iff_false] at pos
    have ul : u<N := ut ▸ lt_mul_of_one_lt_right up qp.one_lt
    have ug : 3≤u := by
      have qd : q∣u := dvd_mul_right q t
      have qu := Nat.le_of_dvd up qd
      by_contra! h
      have q2 : q=2 := by have := qp.two_le; omega
      have u2 : u=2 := by omega
      rw [q2,u2] at ut
      omega
    have un : u∣N := ut ▸ dvd_mul_right u q
    obtain ⟨j,k,j0,jmax,k0,eq⟩:=ih u ul ug ((Nat.primeFactors_mono un (by omega)).trans smooth)
    refine ⟨j,q*k,j0,jmax,Nat.mul_pos qp.pos k0,?_⟩
    intro x
    rw [←ut,←cyclotomic_expand_eq_cyclotomic qp (show q∣u from dvd_mul_right q t) ℤ,
      expand_eval,eq (x^q),←pow_mul]

theorem indexedSupport {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp:p∈n.primeFactors)
    (many : 2≤n.factorization p) (E : Finset ℕ)
    (targets : ∀r∈n.primeFactors,r≠2 → r∣p^n.factorization p+1 →
      orderOf (p:ZMod r)=2*n.factorization p → r∈E) :
    (eval (p:ℤ) (cyclotomic (2*n.factorization p) ℤ)).natAbs.primeFactors ⊆
       E∪(2*n.factorization p).primeFactors := by
  classical
  let e:=n.factorization p
  have ep : e≠0 := by dsimp [e]; omega
  have pr:=Nat.prime_of_mem_primeFactors hp
  have hs:=OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hs.1.ne'] at hs
  have base : p^e+1∣2*n := by
    rw [←hs.2]
    simpa only [e,Nat.add_comm 1] using Finset.dvd_prod_of_mem (fun u=>1+u^n.factorization u) hp
  intro r hr
  obtain ⟨rp,rd,_⟩:=Nat.mem_primeFactors.mp hr
  by_cases hit : r∣2*e
  · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨rp,hit,by positivity⟩)
  · have r2 : r≠2 := fun eq=>hit (eq ▸ dvd_mul_right 2 e)
    have div : r∣p^e+1 := rd.trans (double_cyclo_dvd (by omega : 0<e) pr.one_lt)
    have rn := (rp.dvd_mul.mp (div.trans base)).resolve_left
      (fun h=>r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))
    have ord:=cyclo_order rp (by positivity : 2*e≠0) rd
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ rp).mpr (Or.inr hit)] at ord
    exact Finset.mem_union_left _ (targets r (Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩) r2 div ord)

#print axioms compressIndex
#print axioms indexedSupport
end PrimitiveSmooth1052