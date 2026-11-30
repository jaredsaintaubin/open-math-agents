import SuccessorSieve1052
import Mathlib.NumberTheory.SmoothNumbers

/-! A decreasing weight on Graham's prime paths bounds the sum on all simple odd primes by weights on their terminal vertices. -/
namespace Forest1052
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

def simples (n : ℕ) := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
def repeats (n : ℕ) := n.primeFactors.filter (fun p=>p≠2 ∧ 2≤n.factorization p)
def terminals (n : ℕ) := (simples n).filter (fun p=>∀q∈simples n,¬q∣p+1)

theorem simpleData {n p : ℕ} (hp : p∈simples n) :
    p.Prime ∧ p≠2 ∧ p∈n.primeFactors ∧ n.factorization p=1 ∧ ¬p^2∣n := by
  obtain ⟨pn,p2,pe⟩:=Finset.mem_filter.mp hp
  obtain ⟨pr,_,nz⟩:=Nat.mem_primeFactors.mp pn
  exact ⟨pr,p2,pn,pe,fun h=>by have:= (pr.pow_dvd_iff_le_factorization nz).mp h; omega⟩

theorem growth {n p q : ℕ} (pp : p∈simples n) (qp : q∈simples n) (d : q∣p+1) : 2*q≤p+1 := by
  obtain ⟨pr,p2,_⟩:=simpleData pp
  obtain ⟨qr,q2,_⟩:=simpleData qp
  have evenp : 2∣p+1 := by obtain ⟨v,hv⟩:=pr.odd_of_ne_two p2; exact ⟨v+1,by omega⟩
  have cop := (Nat.coprime_primes Nat.prime_two qr).mpr (Ne.symm q2)
  exact Nat.le_of_dvd (by omega) (cop.mul_dvd_of_dvd_of_dvd evenp d)

theorem terminalSmooth {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈terminals n) :
    p+1 ∈ Nat.factoredNumbers (insert 2 (repeats n)) := by
  obtain ⟨ps,terminal⟩:=Finset.mem_filter.mp hp
  obtain ⟨_,_,pn,pe,_⟩:=simpleData ps
  apply Nat.mem_factoredNumbers_of_primeFactors_subset (by omega)
  intro q hq
  obtain ⟨qr,d,_⟩:=Nat.mem_primeFactors.mp hq
  by_cases two : q=2
  · simp [two]
  apply Finset.mem_insert_of_mem
  have succD : p+1∣2*n := by
    obtain ⟨pos,total⟩:=sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod pos.ne'] at total
    rw [←total]
    simpa [pe,Nat.add_comm 1] using Finset.dvd_prod_of_mem (fun t=>1+t^n.factorization t) pn
  have qn : q∣n := ((Nat.coprime_primes qr Nat.prime_two).mpr two).dvd_of_dvd_mul_left (d.trans succD)
  have mem := Nat.mem_primeFactors.mpr ⟨qr,qn,hn.2.ne'⟩
  have pos:=qr.factorization_pos_of_dvd hn.2.ne' qn
  apply Finset.mem_filter.mpr
  refine ⟨mem,two,?_⟩
  by_contra! low
  exact terminal q (Finset.mem_filter.mpr ⟨mem,two,by omega⟩) d

theorem forestCharge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (a b : ℕ → ℝ)
    (non : ∀q∈simples n,b q≤a q)
    (step : ∀p∈simples n,∀q∈simples n,q∣p+1 → a p ≤ a q-b q) :
    (∑p∈simples n,b p) ≤ ∑p∈terminals n,a p := by
  classical
  let P:=simples n
  let T:=terminals n
  let N:=P\T
  have ts : T⊆P := Finset.filter_subset _ _
  have child (p : ℕ) (hp : p∈N) : ∃q∈P,q∣p+1 := by
    obtain ⟨pp,nt⟩:=Finset.mem_sdiff.mp hp
    by_contra! h
    exact nt (Finset.mem_filter.mpr ⟨pp,h⟩)
  let g (p : ℕ):=if h:p∈N then (child p h).choose else 1
  have prop (p : ℕ) (hp : p∈N) : g p∈P ∧ g p∣p+1 := by simpa [g,hp] using (child p hp).choose_spec
  have inj : Set.InjOn g N := by
    intro p hp r hr eq
    have qprop:=simpleData (prop p hp).1
    have pd:=simpleData (Finset.mem_sdiff.mp hp).1
    have rd:=simpleData (Finset.mem_sdiff.mp hr).1
    exact FinitePath1052.uniqueSuccessor (p:=p) (r:=r) (q:=g p) hn qprop.1 qprop.2.1 qprop.2.2.2.2 pd.2.2.1 rd.2.2.1
      (by simpa only [pd.2.2.2.1,pow_one] using (prop p hp).2)
      (by simpa only [rd.2.2.2.1,pow_one,eq] using (prop r hr).2)
  have sub : N.image g⊆P := by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact (prop p hp).1
  let h (q : ℕ):=a q-b q
  have le : (∑p∈N,a p) ≤ ∑q∈P,h q := calc
    _ ≤ ∑p∈N,h (g p) := Finset.sum_le_sum (fun p hp=>step p (Finset.mem_sdiff.mp hp).1 _ (prop p hp).1 (prop p hp).2)
    _ = ∑q∈N.image g,h q := (Finset.sum_image inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun q hp _=>sub_nonneg.mpr (non q hp))
  have split:=Finset.sum_sdiff ts (f:=a)
  change (∑p∈N,a p)+(∑p∈T,a p)=∑p∈P,a p at split
  dsimp only [h] at le
  rw [Finset.sum_sub_distrib] at le
  change (∑p∈P,b p) ≤ ∑p∈T,a p
  linarith only [split,le]

#print axioms terminalSmooth
#print axioms forestCharge
end Forest1052