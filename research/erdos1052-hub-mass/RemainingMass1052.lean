import NearLinearBaseTail1052
import FablePolynomialBox1052
import CompositeSourceTail1052

/-! With bounded full-order matching, only small bases with exclusively large
full-order primes can obstruct a uniform reciprocal tail at large exponents. -/
namespace Erdos1052.RemainingMass
open PrimitiveSmooth1052 Erdos1052.LargeBaseTail Erdos1052.FablePolynomialBox

private theorem smallBaseDepth {p e r : ℕ} (ep : 2≤e) (small : p<e^2) (rp : r.Prime) :
    (p^e+1).factorization r ≤ e^3 := by
  have two : 2^((p^e+1).factorization r) ≤ p^e+1 := 
    (Nat.pow_le_pow_left rp.two_le _).trans (Nat.le_of_dvd (Nat.succ_pos _)
      ((rp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr le_rfl))
  have base := small.trans_le (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=e)).le 2)
  have upper := Nat.pow_lt_pow_left base (by omega : e≠0)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  apply two.trans
  apply (show p^e+1 ≤ ((2^e)^2)^e from upper).trans
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left (e*e) ep])

private theorem massOfCount {P : Finset ℕ} {Y C : ℕ} (yp : 0<Y) (bound : P.card ≤ C)
    (cut : ∀p∈P,Y^2≤p) : (∑p∈P,(p:ℝ)⁻¹) ≤ (C:ℝ)/Y := by
  have point (p : ℕ) (hp : p∈P) : (p:ℝ)⁻¹ ≤ (Y:ℝ)⁻¹ := by
    apply inv_anti₀ (Nat.cast_pos.mpr yp)
    exact_mod_cast (Nat.le_self_pow (by decide : 2≠0) Y).trans (cut p hp)
  have total := Finset.sum_le_sum point
  rw [Finset.sum_const,nsmul_eq_mul] at total
  exact total.trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity))

theorem tailWithoutDepth {a K : ℕ} (ap : 0<a) :
    ∃T C : ℕ, ∀{n : ℕ},Erdos1052.IsUnitaryPerfect n → ∀P⊆repeatedSources n,
      (∀A⊆P,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) → (∀p∈A,fullEdge n p (f p)) → A.card≤K) →
      (∀p∈P,T≤n.factorization p ∧ ((n.factorization p)^2 ≤ p ∨ 
        ∃r,fullEdge n p r ∧ r≤(n.factorization p)^a)) →
      ∀Y : ℕ,0<Y → (∀p∈P,Y^2≤p) → (∑p∈P,(p:ℝ)⁻¹)≤(C:ℝ)/Y := by
  classical
  let M := 4^(max 64 K)
  let N := (16^(max 16 (a*K)))^a
  let C := 4*a*(4*(a*3)+1)*K^2
  refine ⟨max M N,17*K+C,?_⟩
  intro n hn P mem matchBound good Y yp cut
  obtain ⟨A,subA,E,aCap,eCap,cover⟩ := matchingCover matchBound
  let V := P \ A
  let B := V.filter (fun p => (n.factorization p)^2 ≤ p)
  let D := V \ B
  have sv : V⊆P := Finset.sdiff_subset
  have sb : B⊆V := Finset.filter_subset .. 
  have sd : D⊆V := Finset.sdiff_subset
  have sumA := massOfCount yp aCap (fun p hp => cut p (subA hp))
  have sumB := largeBaseTail hn B E ((sb.trans sv).trans mem) eCap (fun p hp => cover p (sb hp)) yp (by
    intro p hp
    exact ⟨(le_max_left ..).trans (good p (sv (sb hp))).1, (Finset.mem_filter.mp hp).2, cut p (sv (sb hp))⟩)
  have outside (p : ℕ) (hp : p∈D) : p < (n.factorization p)^2 := by
    by_contra! h
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨sd hp,h⟩)
  have cardD : D.card ≤ C := by
    apply polynomialBoxCount (b:=3) hn ap D E ((sd.trans sv).trans mem) eCap (fun p hp => cover p (sd hp))
      (fun p hp => (le_max_right ..).trans (good p (sv (sd hp))).1)
    · intro p hp
      exact (good p (sv (sd hp))).2.resolve_left (Nat.not_le_of_lt (outside p hp))
    · intro p hp r edge
      have rep := Finset.mem_filter.mp (mem (sv (sd hp)))
      have ep := (Nat.prime_of_mem_primeFactors rep.1).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rep.1)
      exact smallBaseDepth (by omega) (outside p hp) (Nat.prime_of_mem_primeFactors edge.1)
  have sumD := massOfCount yp cardD (fun p hp => cut p (sv (sd hp)))
  have eqP := Finset.sum_sdiff subA (f:=fun p : ℕ=>(p:ℝ)⁻¹)
  have eqV := Finset.sum_sdiff sb (f:=fun p : ℕ=>(p:ℝ)⁻¹)
  change (∑p∈V,(p:ℝ)⁻¹) + _ = _ at eqP
  change (∑p∈D,(p:ℝ)⁻¹) + _ = _ at eqV
  have countE : (E.card : ℝ) ≤ K := by exact_mod_cast eCap
  have major : 16*(E.card:ℝ)/Y ≤ 16*K/Y := by gcongr
  rw [←eqP,←eqV]
  apply (add_le_add (add_le_add sumD (sumB.trans major)) sumA).trans_eq
  push_cast
  ring

theorem tailAtAnySlope {a k K : ℕ} (ap : 0<a) (kp : 0<k) :
    ∃T C : ℕ, ∀{n : ℕ},Erdos1052.IsUnitaryPerfect n → ∀P⊆repeatedSources n,
      (∀A⊆P,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) → (∀p∈A,fullEdge n p (f p)) → A.card≤K) →
      (∀p∈P,T≤n.factorization p ∧ ((n.factorization p)^(k+1) ≤ p^k ∨ 
        ∃r,fullEdge n p r ∧ r≤(n.factorization p)^a)) →
      ∀Y : ℕ,0<Y → (∀p∈P,Y^(k+1)≤p) → (∑p∈P,(p:ℝ)⁻¹)≤(C:ℝ)/Y := by
  classical
  let M := 4^(max 64 K)
  let N := (16^(max 16 (a*K)))^a
  let C := 4*a*(4*(a*3)+1)*K^2
  refine ⟨max M N,(1+4*2^k)*K+C,?_⟩
  intro n hn P mem matchBound good Y yp cut
  obtain ⟨A,subA,E,aCap,eCap,cover⟩ := matchingCover matchBound
  let V := P \ A
  let B := V.filter (fun p => (n.factorization p)^(k+1) ≤ p^k)
  let D := V \ B
  have sv : V⊆P := Finset.sdiff_subset
  have sb : B⊆V := Finset.filter_subset .. 
  have sd : D⊆V := Finset.sdiff_subset
  have cutSq (p : ℕ) (hp : p∈P) : Y^2 ≤ p :=
    (Nat.pow_le_pow_right yp (by omega : 2≤k+1)).trans (cut p hp)
  have sumA := massOfCount yp aCap (fun p hp => cutSq p (subA hp))
  have sumB := nearLinearTail hn B E ((sb.trans sv).trans mem) eCap (fun p hp => cover p (sb hp)) yp (by
    intro p hp
    exact ⟨(le_max_left ..).trans (good p (sv (sb hp))).1, (Finset.mem_filter.mp hp).2, cut p (sv (sb hp))⟩)
  have outside (p : ℕ) (hp : p∈D) : p^k < (n.factorization p)^(k+1) := by
    by_contra! h
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨sd hp,h⟩)
  have cardD : D.card ≤ C := by
    apply polynomialBoxCount (b:=3) hn ap D E ((sd.trans sv).trans mem) eCap (fun p hp => cover p (sd hp))
      (fun p hp => (le_max_right ..).trans (good p (sv (sd hp))).1)
    · intro p hp
      exact (good p (sv (sd hp))).2.resolve_left (Nat.not_le_of_lt (outside p hp))
    · intro p hp r edge
      have rep := Finset.mem_filter.mp (mem (sv (sd hp)))
      have ep := (Nat.prime_of_mem_primeFactors rep.1).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rep.1)
      have less : p < (n.factorization p)^2 := by
        apply (Nat.pow_lt_pow_iff_left kp.ne').mp
        rw [←pow_mul]
        exact (outside p hp).trans_le (Nat.pow_le_pow_right ep (by omega))
      exact smallBaseDepth (by omega) less (Nat.prime_of_mem_primeFactors edge.1)
  have sumD := massOfCount yp cardD (fun p hp => cutSq p (sv (sd hp)))
  have eqP := Finset.sum_sdiff subA (f:=fun p : ℕ=>(p:ℝ)⁻¹)
  have eqV := Finset.sum_sdiff sb (f:=fun p : ℕ=>(p:ℝ)⁻¹)
  change (∑p∈V,(p:ℝ)⁻¹) + _ = _ at eqP
  change (∑p∈D,(p:ℝ)⁻¹) + _ = _ at eqV
  have countE : (E.card : ℝ) ≤ K := by exact_mod_cast eCap
  have major : 4*(2:ℝ)^k*E.card/Y ≤ 4*(2:ℝ)^k*K/Y := by gcongr
  rw [←eqP,←eqV]
  apply (add_le_add (add_le_add sumD (sumB.trans major)) sumA).trans_eq
  push_cast
  ring


#print axioms tailWithoutDepth
#print axioms tailAtAnySlope
end Erdos1052.RemainingMass