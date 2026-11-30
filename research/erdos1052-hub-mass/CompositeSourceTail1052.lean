import MatchedRadicalTails1052

/-! Combining the two ranges of prime base size in the reciprocal-tail question. -/
namespace PrimitiveSmooth1052

theorem unrestrictedBaseTail (poly : polynomialCyclotomicCount) (K : ℕ) (allowed : ℕ→Prop)
    (count : ∀d : ℕ, ∃C : ℕ, ∀{n : ℕ}, Erdos1052.IsUnitaryPerfect n →
      ∀E P : Finset ℕ, E.card≤K → P⊆repeatedSources n →
      (∀p∈P, (allowed (n.factorization p) ∧ p≤(2*n.factorization p+1)^d) ∧
        ∀r,fullEdge n p r → r∈E) → P.card≤C) :
    ∃B : ℕ, ∀{n : ℕ}, Erdos1052.IsUnitaryPerfect n → ∀P⊆repeatedSources n,
      (∀A⊆P,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
        (∀p∈A,fullEdge n p (f p)) → A.card≤K) →
      (∀p∈P,allowed (n.factorization p)) →
      ∀Y : ℕ, 0<Y → (∀p∈P,Y^2≤p) → (∑p∈P,(p:ℝ)⁻¹)≤(B:ℝ)/Y := by
  classical
  obtain ⟨C,d,high⟩ := matchedRadicalTail poly K
  obtain ⟨c,low⟩ := count d
  refine ⟨C+c+K,?_⟩
  intro n hn P ps matching good Y yp cutoff
  let T := P.filter (fun p=>(radicalHeight (2*n.factorization p)+1)^d≤p)
  let Q := P\T
  have tp : T⊆P := Finset.filter_subset _ _
  have qp : Q⊆P := Finset.sdiff_subset
  have tail := high hn T (tp.trans ps)
    (fun A sub=>matching A (sub.trans tp)) Y yp
    (fun p hp=>⟨cutoff p (tp hp),(Finset.mem_filter.mp hp).2⟩)
  have matchQ : ∀A⊆Q,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
      (∀p∈A,fullEdge n p (f p)) → A.card≤K :=
    fun A sub=>matching A (sub.trans qp)
  obtain ⟨A,aq,E,ac,ec,cover⟩ := matchingCover matchQ
  have card := low hn E (Q\A) ec ((Finset.sdiff_subset.trans qp).trans ps) (by
    intro p hp
    have mem := qp (Finset.mem_sdiff.mp hp).1
    have small : p < (radicalHeight (2*n.factorization p)+1)^d := by
      by_contra! h
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).2 (Finset.mem_filter.mpr ⟨mem,h⟩)
    have rep := Finset.mem_filter.mp (ps mem)
    have pos := (Nat.prime_of_mem_primeFactors rep.1).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rep.1)
    have two : 2≤n.factorization p := by obtain ⟨_,_,ne⟩:=rep; omega
    have z : 0 < 2*n.factorization p := by omega
    have radical : radicalHeight (2*n.factorization p) ≤ 2*n.factorization p := by
      exact max_le (by omega) (Nat.le_of_dvd z (Nat.prod_primeFactors_dvd _))
    exact ⟨⟨good p mem,small.le.trans (Nat.pow_le_pow_left (Nat.add_le_add_right radical 1) _)⟩,cover p hp⟩)
  have cQ : Q.card ≤ c+K := by
    have := Finset.card_sdiff_add_card_eq_card aq
    omega
  have point (p : ℕ) (hp : p∈Q) : (p:ℝ)⁻¹≤(Y:ℝ)⁻¹ := by
    apply inv_anti₀ (Nat.cast_pos.mpr yp)
    exact_mod_cast (Nat.le_self_pow (by decide : 2≠0) Y).trans (cutoff p (qp hp))
  have qsum := Finset.sum_le_sum point
  rw [Finset.sum_const,nsmul_eq_mul] at qsum
  have cq : (Q.card:ℝ)≤(c:ℝ)+K := by exact_mod_cast cQ
  have qtail := qsum.trans (mul_le_mul_of_nonneg_right cq (by positivity))
  rw [←Finset.sum_sdiff tp (f:=fun p : ℕ=>(p:ℝ)⁻¹)]
  change (∑p∈Q,(p:ℝ)⁻¹)+(∑p∈T,(p:ℝ)⁻¹)≤_
  push_cast
  rw [div_eq_mul_inv] at tail ⊢
  linarith only [tail,qtail]

#print axioms unrestrictedBaseTail
end PrimitiveSmooth1052
