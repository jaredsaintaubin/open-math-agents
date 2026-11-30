import PrimitiveDivisorPacking1052
import SmoothPrimitiveRank1052

/-! If there are at least two repeated odd bases, there are two disjoint
full-order edges, even when the original two bases share a recipient. -/
namespace PrimitiveSmooth1052

theorem hasFullEdge {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp:p∈repeatedSources n) :
    ∃r,fullEdge n p r := by
  obtain ⟨pm,p2,er⟩:=Finset.mem_filter.mp hp
  have ep:=(Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  have mem : n.factorization p∈Forest1052.eligibleLevels p (n.factorization p) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,ep.ne'⟩,by omega,by simp [Nat.div_self ep],Or.inl p2⟩
  obtain ⟨r,rn,r2,sup,ord,_⟩:=Forest1052.levelWitness hn pm mem
  exact ⟨r,rn,r2,sup,ord⟩

theorem edgeNe {n p r : ℕ} (p0:p∈n.primeFactors) (edge:fullEdge n p r) : p≠r := by
  rintro rfl
  have pp:=Nat.prime_of_mem_primeFactors p0
  have pos:=pp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp p0).2.2 (Nat.dvd_of_mem_primeFactors p0)
  exact pp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p pos.ne')).mp edge.2.2.1)

theorem twoEdges {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (many:2≤(repeatedSources n).card) :
    ∃p∈repeatedSources n,∃q∈repeatedSources n,∃r s,p≠q ∧ r≠s ∧ fullEdge n p r ∧ fullEdge n q s := by
  obtain ⟨p,pm,q,qm,ne⟩:=Finset.one_lt_card.mp many
  obtain ⟨r,pe⟩:=hasFullEdge hn pm
  obtain ⟨s,qe⟩:=hasFullEdge hn qm
  by_cases diff:r=s
  · subst s
    have one : ({p,q}:Finset ℕ)⊆n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact (Finset.mem_filter.mp pm).1
      · exact (Finset.mem_filter.mp qm).1
    have pair : ({p,q}:Finset ℕ).filter (fun a=>r∣a^n.factorization a+1)={p,q} := by
      apply Finset.filter_eq_self.mpr
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact pe.2.2.1
      · exact qe.2.2.1
    have cap:=Forest1052.incomingCapacity hn (Nat.prime_of_mem_primeFactors pe.1) pe.2.1 {p,q} one
    rw [pair,Finset.card_pair ne] at cap
    have rm:r∈repeatedSources n := Finset.mem_filter.mpr ⟨pe.1,pe.2.1,by omega⟩
    obtain ⟨t,rt⟩:=hasFullEdge hn rm
    exact ⟨p,pm,r,rm,r,t,edgeNe (Finset.mem_filter.mp pm).1 pe,edgeNe pe.1 rt,pe,rt⟩
  · exact ⟨p,pm,q,qm,r,s,ne,diff,pe,qe⟩

#print axioms twoEdges
end PrimitiveSmooth1052