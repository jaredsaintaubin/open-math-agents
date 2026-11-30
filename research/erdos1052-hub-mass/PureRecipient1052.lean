import SharedRecipientReverse1052

/-! Reverse multiplicative orders and the valuation available at a common target. -/
namespace SharedRecipient1052
open PrimitiveSmooth1052

/-- Lifting in the two directions of a pure cyclotomic value. -/
theorem reverseFermat {p r k : ℕ} (pp : p.Prime) (odd : Odd p) (rb : 1 < r)
    (kp : k ≠ 0) (once : (r^k-1).factorization p = 1) :
    ¬ p ∣ k ∧ (r^(p-1)-1).factorization p = 1 := by
  let : Fact p.Prime := ⟨pp⟩
  have qpos : p-1 ≠ 0 := by have := pp.one_lt; omega
  have xgt := Nat.one_lt_pow kp rb
  have ygt := Nat.one_lt_pow qpos rb
  have dx : p ∣ r^k-1 := Nat.dvd_of_factorization_pos (by omega : (r^k-1).factorization p ≠ 0)
  have notBoth (z : ℕ) (hz : 1 < z) (h : p ∣ z-1) : ¬p ∣ z := by
    intro dz
    have d := Nat.dvd_sub dz h
    exact pp.not_dvd_one ((show z-(z-1)=1 by omega) ▸ d)
  have xr := notBoth _ xgt dx
  have nr : ¬p ∣ r := fun d => xr (d.trans (dvd_pow_self _ kp))
  have dy := (Nat.ModEq.pow_card_sub_one_eq_one pp (pp.coprime_iff_not_dvd.mpr nr).symm).symm.dvd'
  have yr := notBoth _ ygt dy
  have left := padicValNat.pow_sub_pow odd (x:=r^k) (y:=1) xgt dx xr qpos
  have right := padicValNat.pow_sub_pow odd (x:=r^(p-1)) (y:=1) ygt dy yr kp
  simp only [one_pow, ←pow_mul] at left right
  rw [mul_comm k (p-1)] at left
  rw [←Nat.factorization_def _ pp,←Nat.factorization_def _ pp] at left right
  have npred : ¬p∣p-1 := fun d => notBoth p pp.one_lt d (dvd_refl p)
  have valpred := Nat.factorization_eq_zero_of_not_dvd npred
  have valpos := pp.factorization_pos_of_dvd (by omega : r^(p-1)-1 ≠ 0) dy
  rw [←Nat.factorization_def (p-1) pp,valpred,once,add_zero] at left
  rw [←Nat.factorization_def k pp,left] at right
  refine ⟨?_,by omega⟩
  intro d
  have := pp.factorization_pos_of_dvd kp d
  omega

theorem pureOrder {p l r k : ℕ} (pp : p.Prime) (po : Odd p) (lp : l.Prime) (lo : l ≠ 2)
    (rb : 1 < r) (kp : k ≠ 0) (pure : primitiveValue p l = r^k) :
    orderOf (r : ZMod p) ∣ k ∧ ¬p ∣ k ∧ (r^(p-1)-1).factorization p = 1 := by
  have once := reverseOnce pp lp lo
  rw [pure] at once
  have d : p ∣ r^k-1 := Nat.dvd_of_factorization_pos (by omega : (r^k-1).factorization p ≠ 0)
  have mo := (Nat.modEq_iff_dvd' (Nat.one_lt_pow kp rb).le).mpr d
  have eq := (ZMod.natCast_eq_natCast_iff ..).mpr mo.symm
  exact ⟨orderOf_dvd_of_pow_eq_one (by simpa using eq), reverseFermat pp po rb kp once⟩

/-- Every source consumes at least its reverse order in the exponent of the common recipient. -/
theorem commonOrderBudget {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors.erase 2) (P : Finset ℕ) (ps : P ⊆ repeatedSources n)
    (high : ∀p∈P, (n.factorization p).Prime ∧ p+1 < n.factorization p)
    (closed : ∀p∈P, ∀q, fullEdge n p q → q=r) :
    (∑p∈P, orderOf (r : ZMod p)) ≤ n.factorization r ∧
    ∀p∈P, (r^(p-1)-1).factorization p = 1 := by
  classical
  let V := fun p : ℕ => primitiveValue p (n.factorization p)
  have rp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
  have loc := primeExponentBudget hn P {r} ps high (fun p hp q h => Finset.mem_singleton.mpr (closed p hp q h))
  rw [Finset.singleton_inter_of_mem hr, Finset.prod_singleton] at loc
  change (∏p∈P, V p) ∣ r^n.factorization r at loc
  have primebase (p : ℕ) (hp : p ∈ P) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (ps hp)).1
  have valpos (p : ℕ) (hp : p ∈ P) : 0 < V p := valuePos (primebase p hp).one_lt (high p hp).1.pos
  have point (p : ℕ) (hp : p ∈ P) :
      orderOf (r : ZMod p) ≤ (V p).factorization r ∧ (r^(p-1)-1).factorization p = 1 := by
    have pp := primebase p hp
    have lp := (high p hp).1
    have lt := (high p hp).2
    have lo : n.factorization p ≠ 2 := by have := pp.two_le; omega
    obtain ⟨k, _, pure⟩ := (Nat.dvd_prime_pow rp).mp ((Finset.dvd_prod_of_mem V hp).trans loc)
    have kp : k ≠ 0 := by
      rintro rfl
      have once := reverseOnce pp lp lo
      change (V p-1).factorization p = 1 at once
      simp [pure] at once
    have po := pp.odd_of_ne_two (Finset.mem_filter.mp (ps hp)).2.1
    obtain ⟨d, _, fermat⟩ := pureOrder pp po lp lo rp.one_lt kp pure
    exact ⟨by rw [pure,Nat.factorization_pow_self rp]; exact Nat.le_of_dvd (Nat.pos_of_ne_zero kp) d, fermat⟩
  refine ⟨(Finset.sum_le_sum (fun p hp => (point p hp).1)).trans ?_,fun p hp => (point p hp).2⟩
  rw [←Nat.factorization_prod_apply (fun p hp => (valpos p hp).ne')]
  have f := (Nat.factorization_le_iff_dvd (Finset.prod_pos valpos).ne' (pow_pos rp.pos _).ne').mpr loc r
  rwa [Nat.factorization_pow_self rp] at f

#print axioms pureOrder
#print axioms commonOrderBudget
end SharedRecipient1052
