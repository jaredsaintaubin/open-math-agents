import CyclotomicCompression1052
import PrimitiveMatchingCover1052

/-! A bounded matching of full-order recipients controls the number of
components with smooth exponents, conditional on a uniform Thue-Mahler bound. -/
namespace PrimitiveSmooth1052
open Polynomial

def cyclotomicCount : Prop :=
  ∀M s : ℕ,∃C : ℕ,∀T W : Finset ℕ,T.card ≤ s →
    (∀x∈W,2≤x ∧ ∃j : ℕ,3≤j ∧ j≤M ∧
      (eval (x:ℤ) (cyclotomic j ℤ)).natAbs.primeFactors⊆T) → W.card≤C

def repeatedSources (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1)

def smoothSources (n M : ℕ) : Finset ℕ :=
  (repeatedSources n).filter (fun p=>(2*n.factorization p).primeFactors⊆Nat.primesLE (M+2))

def fullEdge (n p r : ℕ) : Prop :=
  r∈n.primeFactors ∧ r≠2 ∧ r∣p^n.factorization p+1 ∧ orderOf (p:ZMod r)=2*n.factorization p

theorem smoothCount (dioph : cyclotomicCount) (M K : ℕ) : ∃C : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → ∀P⊆smoothSources n M,
    (∀A⊆P,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) → (∀p∈A,fullEdge n p (f p)) → A.card≤K) →
    P.card≤C := by
  classical
  let b:=M+2
  let Q:=Nat.primesLE b
  obtain ⟨C,dc⟩:=dioph (indexBound b) (K+Q.card)
  refine ⟨K+C,?_⟩
  intro n hn P inc bound
  obtain ⟨A,ap,E,ka,ke,covered⟩:=matchingCover bound
  let U:=P\A
  have find (p : ℕ) (pu:p∈U) : ∃k : ℕ,0<k ∧ ∃j : ℕ,3≤j ∧ j≤ indexBound b ∧
      (eval ((p^k:ℕ):ℤ) (cyclotomic j ℤ)).natAbs.primeFactors⊆E∪Q := by
    obtain ⟨rep,sm⟩:=Finset.mem_filter.mp (inc (Finset.mem_sdiff.mp pu).1)
    obtain ⟨pm,p2,er⟩:=Finset.mem_filter.mp rep
    have pos:=(Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    have many : 2≤n.factorization p := by omega
    obtain ⟨j,k,j0,jb,k0,eq⟩:=compressIndex b (2*n.factorization p) (by omega) sm
    have sup:=indexedSupport hn pm many E (fun r rn nt dv od=>covered p pu r ⟨rn,nt,dv,od⟩)
    have atp:=eq (p:ℤ)
    refine ⟨k,k0,j,j0,jb,?_⟩
    rw [Nat.cast_pow,←atp]
    exact sup.trans (Finset.union_subset_union (Finset.Subset.refl _) sm)
  choose! k kp ks using find
  let z (p : ℕ):=p^(k p)
  have prime (p : ℕ) (hp:p∈U) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp (inc (Finset.mem_sdiff.mp hp).1)).1).1
  have inj : Set.InjOn z (U:Set ℕ) := by
    intro p hp r hr eq
    have dv : p∣z r := by
      rw [←eq]
      exact dvd_pow_self p (kp p hp).ne'
    exact (Nat.prime_dvd_prime_iff_eq (prime p hp) (prime r hr)).mp ((prime p hp).dvd_of_dvd_pow dv)
  have sz : (E∪Q).card≤K+Q.card := (Finset.card_union_le E Q).trans (Nat.add_le_add_right ke _)
  have boundU:=dc (E∪Q) (U.image z) sz (fun x hx=>by
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    exact ⟨Nat.one_lt_pow (kp p hp).ne' (prime p hp).one_lt,ks p hp⟩)
  rw [Finset.card_image_of_injOn inj] at boundU
  have parts:=Finset.card_sdiff_add_card_eq_card ap
  change (P\A).card≤C at boundU
  omega

#print axioms smoothCount
end PrimitiveSmooth1052