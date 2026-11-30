import RecipientDepthRank1052

/-! No restriction on source prime size is needed at a maximal exponent. -/
namespace Erdos1052.MixedBox
open PrimitiveSmooth1052

private theorem margin (t : ℕ) (lt : 64≤t) : 4*(16*(2*t+4)*t+1)^2 ≤ 2^t := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le lt
  clear lt
  induction z with
  | zero => decide
  | succ z ih =>
    rw [show 64+(z+1)=(64+z)+1 by omega,pow_succ (2:ℕ)]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    ring_nf
    omega

theorem manyBins {n J t h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp' : 0<h)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,fullEdge n p r → r∈E)
    (src : ∀p∈P,n.factorization p<4^((t+1)*h))
    (rec : ∀r∈E,n.factorization r<4^((t+1)*h))
    (shared : ∀p∈P,∀q∈P,p≠q → 2*(16*(2*t+4)*(h*J)+1)*(2^(t+1)*(16*(2*t+4)*(h*J))+1) ≤
        (n.factorization p).gcd (n.factorization q)) : P.card≤(2*h)*E.card := by
  let D := 2^(t+1)
  have db : 1<D := Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)
  have sq : D^(2*h)=4^((t+1)*h) := by
    have base : D^2=4^(t+1) := by dsimp [D]; rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    rw [pow_mul,base,pow_mul]
  rw [Nat.mul_comm]
  apply rankAtValuation (G:=h*(2*t+4)) (J:=J) hn db P E mem cap closed _ (fun r hr=>sq ▸ rec r hr) _
  · intro p hp
    let e := n.factorization p
    have pm := (Finset.mem_filter.mp (mem hp)).1
    have ep : 0<e := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors pm)
    have pos : 0<2*e := by omega
    have lim := Nat.mul_lt_mul_of_pos_left (src p hp) (by decide : 0<2)
    have powEq : 2*4^((t+1)*h)=2^(2*((t+1)*h)+1) := by rw [pow_succ' (2:ℕ) (2*((t+1)*h)),pow_mul (2:ℕ) 2 ((t+1)*h)]; norm_num
    rw [powEq] at lim
    have logBound := Nat.log_lt_of_lt_pow pos.ne' lim
    exact (show e≤2*e by omega).trans ((totientLoss pos).trans
      (Nat.mul_le_mul_right _ (by change Nat.log 2 (2*e) < _ at logBound; nlinarith : Nat.log 2 (2*e)+1≤h*(2*t+4))))
  · intro p hp q hq ne
    apply le_trans _ (shared p hp q hq ne)
    dsimp [D]
    ring_nf
    omega

/-- If all source and recipient exponents are at most d^h, any collection whose
exponents have pairwise gcd at least d has at most 2h sources per permitted recipient.
The source primes and their relative sizes are unrestricted. -/
theorem polynomialDepthRank {n J d h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hh : 0<h)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,fullEdge n p r → r∈E)
    (src : ∀p∈P,n.factorization p≤d^h) (rec : ∀r∈E,n.factorization r≤d^h)
    (common : ∀p∈P,∀q∈P,p≠q → d≤(n.factorization p).gcd (n.factorization q))
    (large : 4^(max 64 (h*J)) ≤ d) : P.card≤(2*h)*E.card := by
  let t := Nat.log 4 d
  have lo : max 64 (h*J)≤t := Nat.le_log_of_pow_le (by decide) large
  have dp : d≠0 := (lt_of_lt_of_le (pow_pos (by decide : 0<4) _) large).ne'
  have base : 4^t ≤ d := Nat.pow_log_le_self 4 dp
  have high := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<4) d) hh.ne'
  change d^h<(4^(t+1))^h at high
  rw [←pow_mul] at high
  apply manyBins hn hh P E mem cap closed (fun p hp=>(src p hp).trans_lt high)
    (fun r hr=>(rec r hr).trans_lt high) _
  intro p hp q hq ne
  apply le_trans _ (base.trans (common p hp q hq ne))
  let b := 16*(2*t+4)*(h*J)
  have jt : h*J≤t := le_trans (le_max_right ..) lo
  have coeff : 4*(b+1)^2 ≤ 2^t := by
    apply le_trans _ (margin t ((le_max_left ..).trans lo))
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ jt) 1) 2)
  have pos : 1≤2^t := Nat.one_le_pow' _ _
  change 2*(b+1)*(2^(t+1)*b+1) ≤ 4^t
  calc
    _ ≤ 4*(b+1)^2*2^t := by rw [pow_succ']; nlinarith only [Nat.mul_le_mul_left (b+1) pos]
    _ ≤ 2^t*2^t := Nat.mul_le_mul_right _ coeff
    _ = 4^t := by rw [←Nat.mul_pow]

theorem twoBins {n J t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,fullEdge n p r → r∈E)
    (src : ∀p∈P,n.factorization p<4^(t+1))
    (rec : ∀r∈E,n.factorization r<4^(t+1))
    (shared : ∀p∈P,∀q∈P,p≠q → 2*(16*(2*t+4)*J+1)*(2^(t+1)*(16*(2*t+4)*J)+1) ≤
        (n.factorization p).gcd (n.factorization q)) : P.card≤2*E.card := by
  simpa using manyBins (h:=1) hn (by decide) P E mem cap closed (by simpa using src)
    (by simpa using rec) (by simpa using shared)

/-- A common exponent at least as large as all recipient exponents needs at least
one allowed recipient for every two source primes, once the exponent is large. -/
theorem topLevelRank {n J e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,fullEdge n p r → r∈E)
    (exactE : ∀p∈P,n.factorization p=e) (rec : ∀r∈E,n.factorization r≤e)
    (large : 4^(max 64 J) ≤ e) : P.card≤2*E.card := by
  simpa using polynomialDepthRank (h:=1) (d:=e) hn (by decide) P E mem cap closed
    (fun p hp=>by simp [exactE p hp]) (by simpa using rec)
    (fun p hp q hq _=>by simp [exactE p hp,exactE q hq]) (by simpa using large)

#print axioms polynomialDepthRank
#print axioms twoBins
#print axioms topLevelRank
end Erdos1052.MixedBox