import MixedValuationGap1052
import TotientMixedRank1052

/-! Partition the valuations at each recipient. The resulting count places no
upper or lower bound on the source prime bases or their relative sizes. -/
namespace Erdos1052.MixedBox
open PrimitiveSmooth1052

theorem rankAtValuation {n G J D B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (db : 1<D)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,fullEdge n p r → r∈E)
    (density : ∀p∈P, n.factorization p ≤ G*(2*n.factorization p).totient)
    (depth : ∀r∈E,n.factorization r < D^B)
    (shared : ∀p∈P,∀q∈P,p≠q → 2*(2*(8*G*J)+1)*(2*(D*(8*G*J))+1) ≤
        (n.factorization p).gcd (n.factorization q)) :
    P.card ≤ E.card*B := by
  classical
  let e := fun p=>n.factorization p
  let H := 8*G*J
  have pick (p : ℕ) (hp : p∈P) : ∃r k : ℕ,r∈E ∧ r.Prime ∧ r≠2 ∧
      0<k ∧ r^k∣p^(e p)+1 ∧ p^(e p)≤(r^k)^H ∧ k<D^B := by
    obtain ⟨r,hr,rp,nt,k,kp,dv,sz⟩ := heavyRecipient hn (mem hp) E cap (closed p hp) (density p hp)
    have count := (rp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp dv
    have budget : (p^(e p)+1).factorization r≤n.factorization r := by
      rw [←Forest1052.oddCapacity hn rp nt]
      exact Finset.single_le_sum (f:=fun q : ℕ=>(q^(n.factorization q)+1).factorization r)
        (fun q _=>Nat.zero_le _) (Finset.mem_filter.mp (mem hp)).1
    exact ⟨r,k,hr,rp,nt,kp,dv,sz,count.trans_lt (budget.trans_lt (depth r hr))⟩
  choose! r k spec using pick
  let tag := fun p=> (r p,Nat.log D (k p))
  have maps : Set.MapsTo tag P ((E ×ˢ Finset.range B : Finset (ℕ×ℕ)) : Set (ℕ×ℕ)) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨(spec p hp).1,Finset.mem_range.mpr (Nat.log_lt_of_lt_pow (spec p hp).2.2.2.1.ne' (spec p hp).2.2.2.2.2.2)⟩
  have comparable {i j : ℕ} (ip : 0 < i) (jp : 0<j) (same : Nat.log D i=Nat.log D j) : i≤D*j := by
    have hi := Nat.lt_pow_succ_log_self db i
    rw [pow_succ',same] at hi
    exact hi.le.trans (Nat.mul_le_mul_left D (Nat.pow_log_le_self D jp.ne'))
  have inj : Set.InjOn tag P := by
    intro p hp q hq eq
    have same : r p=r q := congrArg Prod.fst eq
    have bin : Nat.log D (k p)=Nat.log D (k q) := congrArg Prod.snd eq
    by_contra diff
    obtain ⟨_,rp,nt,ip,pd,pm,_⟩ := spec p hp
    obtain ⟨_,_,_,jp,qd,qm,_⟩ := spec q hq
    rw [←same] at qd qm
    have prime (x : ℕ) (hx : x∈P) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1
    have pos (x : ℕ) (hx : x∈P) := (prime x hx).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1)
    exact (Nat.not_le_of_lt (valuationGap (prime p hp) (prime q hq) diff rp nt (pos p hp)
      (pos q hq) ip jp pd qd pm qm (comparable ip jp bin) (comparable jp ip bin.symm))) (shared p hp q hq diff)
  simpa using Finset.card_le_card_of_injOn (t:=E ×ˢ Finset.range B) tag maps inj

#print axioms rankAtValuation
end Erdos1052.MixedBox