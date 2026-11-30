import MultiSourceBox1052

/-! Fully multiplicative bound on the side of the residue box. -/
namespace Erdos1052.MultiSourceBox

theorem rankVolume {r k L A H : ℕ} (U : Finset ℕ) (e : ℕ → ℕ)
    (prime : ∀ p ∈ U, p.Prime) (rp : r.Prime) (rOdd : r≠2) (kp : 0<k) (lp : 0<L)
    (positive : ∀ p ∈ U, 0 < e p) (dv : ∀ p ∈ U, r^k ∣ p^(e p)+1)
    (common : ∀ p ∈ U, 2*e p ∣ L) (hp : 0<H)
    (power : ∀ p ∈ U, p^(e p) ≤ (r^k)^H)
    (side : ∀ p ∈ U, A*((U.card+1)*H) ≤ e p) :
    (A+1)^U.card ≤ L := by
  by_contra! room
  have lower := multiBox U e prime rp rOdd kp lp positive dv common room
  let C := (U.card+1)*H
  have pm : 1 < r^k := Nat.one_lt_pow kp.ne' rp.one_lt
  have cap : H*U.card < C := by
    dsimp [C]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm U.card H]
    omega
  have upper : (∏p∈U,p^A)^C ≤ (r^k)^(H*U.card) := calc
    _ = ∏p∈U,p^(A*C) := by simp only [Finset.prod_pow, pow_mul]
    _ ≤ ∏_p∈U,(r^k)^H := Finset.prod_le_prod' (fun p h =>
      (Nat.pow_le_pow_right (prime p h).pos (side p h)).trans (power p h))
    _ = _ := by rw [Finset.prod_const,pow_mul]
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left lower C)) (upper.trans_lt (Nat.pow_lt_pow_right pm cap))

#print axioms rankVolume
end Erdos1052.MultiSourceBox
