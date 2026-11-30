import TotientMixedRank1052

/-! Shared large exponent divisors force sparse prime-base intervals, hence a uniform reciprocal estimate. -/
namespace Erdos1052.MixedBox
open PrimitiveSmooth1052

private theorem reciprocalBands (P : Finset ℕ) {Y J : ℕ} (yp : 0<Y)
    (cut : ∀p∈P,Y≤p)
    (band : ∀B : ℕ,0<B → (P.filter (fun p=>B≤p ∧ p<2*B)).card≤J) :
    (∑p∈P,(p:ℝ)⁻¹) ≤ 2*(J:ℝ)/Y := by
  classical
  let j := fun p : ℕ => Nat.log 2 (p/Y)
  let T := P.image j
  have inside (p : ℕ) (hp : p∈P) : 2^(j p)*Y≤p ∧ p<2*(2^(j p)*Y) := by
    have pos := Nat.div_pos (cut p hp) yp
    have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) (p/Y)
    rw [pow_succ'] at hi
    exact ⟨(Nat.le_div_iff_mul_le yp).mp (Nat.pow_log_le_self 2 pos.ne'),by
      simpa [j,mul_assoc] using (Nat.div_lt_iff_lt_mul yp).mp hi⟩
  have mass (i : ℕ) (hi : i∈T) :
      (∑p∈P.filter (fun p=>j p=i),(p:ℝ)⁻¹) ≤ ((J:ℝ)/Y)*(1/2:ℝ)^i := by
    let S := P.filter (fun p=>j p=i)
    let B := 2^i*Y
    have bp : 0<B := Nat.mul_pos (by positivity) yp
    have bounds (p : ℕ) (hp : p∈S) : B≤p ∧ p<2*B := by
      obtain ⟨pm,eq⟩ := Finset.mem_filter.mp hp
      simpa [eq,B] using inside p pm
    have sub : S⊆P.filter (fun p=>B≤p ∧ p<2*B) := fun p hp=>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,bounds p hp⟩
    have num : S.card≤J := (Finset.card_le_card sub).trans (band B bp)
    have s := Finset.sum_le_sum (s:=S) (f:=fun p : ℕ=>(p:ℝ)⁻¹) (g:=fun _=>(B:ℝ)⁻¹)
      (fun p hp=>inv_anti₀ (Nat.cast_pos.mpr bp) (by exact_mod_cast (bounds p hp).1))
    rw [Finset.sum_const,nsmul_eq_mul] at s
    apply s.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr num) (by positivity)).trans_eq ?_)
    dsimp only [B]
    push_cast
    rw [one_div,inv_pow,mul_inv_rev,div_eq_mul_inv]
    ring
  have all := Finset.sum_le_sum mass
  rw [Finset.sum_fiberwise_of_maps_to (fun p hp=>Finset.mem_image_of_mem j hp),←Finset.mul_sum] at all
  have series := (hasSum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).summable.sum_le_tsum T
    (fun i _=>by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at series
  norm_num at series
  exact all.trans ((mul_le_mul_of_nonneg_left series (by positivity : 0≤(J:ℝ)/Y)).trans_eq (by ring))

/-- The bases can range from Y to infinity. Only the exponents, their pairwise gcds,
and the number of permitted recipients enter the estimate. -/
theorem sharedDivisorTail {n J R U Y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rp : 0<R)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,fullEdge n p r → r∈E) (limit : ∀p∈P,n.factorization p≤U)
    (rangeE : ∀p∈P,∀q∈P,n.factorization p≤R*n.factorization q)
    (shared : ∀p∈P,∀q∈P,p≠q → 2*(2*((8*(Nat.log 2 (2*U)+1)*J)*(2*R))+1)^2 ≤
      (n.factorization p).gcd (n.factorization q)) (yp : 0<Y) (cut : ∀p∈P,Y≤p) :
    (∑p∈P,(p:ℝ)⁻¹) ≤ 2*(E.card:ℝ)/Y := by
  apply reciprocalBands P yp cut
  intro B bp
  let S := P.filter (fun p=>B≤p ∧ p<2*B)
  have sub : S⊆P := Finset.filter_subset _ _
  apply rankAtHeight (J:=J) (D:=2*R) (U:=U) hn (by omega) S E (sub.trans mem) cap
    (fun p hp=>closed p (sub hp)) (fun p hp=>limit p (sub hp)) _ (fun p hp q hq=>shared p (sub hp) q (sub hq))
  intro p hp q hq
  have pq := (Finset.mem_filter.mp hp).2.2
  have qb := (Finset.mem_filter.mp hq).2.1
  have qp := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (mem (sub hq))).1).two_le
  have psmall : p≤q^2 := by nlinarith [Nat.mul_le_mul_right q qp]
  calc
    p^(n.factorization p) ≤ (q^2)^(n.factorization p) := Nat.pow_le_pow_left psmall _
    _ ≤ (q^2)^(R*n.factorization q) := Nat.pow_le_pow_right (by positivity) (rangeE p (sub hp) q (sub hq))
    _ = (q^(n.factorization q))^(2*R) := by rw [←pow_mul,←pow_mul]; congr 1; ring

#print axioms sharedDivisorTail
end Erdos1052.MixedBox
