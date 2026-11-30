import Mathlib

/-! Count products of powers of distinct primes in the cyclic units modulo a prime power. -/
namespace Erdos1052.MultiSourceBox

/-- If every source has multiplicative order dividing L modulo r^k, too many
small products force their largest product to reach the modulus. -/
theorem multiBox {r k L A : ℕ} (U : Finset ℕ) (e : ℕ → ℕ)
    (prime : ∀ p ∈ U, p.Prime) (rp : r.Prime) (rOdd : r≠2) (kp : 0<k) (lp : 0<L)
    (positive : ∀ p ∈ U, 0 < e p) (dv : ∀ p ∈ U, r^k ∣ p^(e p)+1)
    (common : ∀ p ∈ U, 2*e p ∣ L) (room : L < (A+1)^U.card) :
    r^k ≤ ∏ p ∈ U, p^A := by
  classical
  by_contra! small
  let M := r^k
  let : NeZero M := ⟨(pow_pos rp.pos k).ne'⟩
  let : IsCyclic (ZMod M)ˣ := ZMod.isCyclic_units_of_prime_pow r rp rOdd k
  have cop (p : U) : p.val.Coprime M := by
    have no : ¬ r ∣ p.val := by
      intro h
      have bad := (dvd_pow_self r kp.ne').trans (dv p p.property)
      exact rp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self _ (positive p p.property).ne'))).mp bad)
    exact (rp.coprime_iff_not_dvd.mpr no).symm.pow_right _
  let u (p : U) := ZMod.unitOfCoprime p.val (cop p)
  have root (p : U) : (u p)^L = 1 := by
    have hd := (ZMod.natCast_eq_zero_iff ..).mpr (dv p p.property)
    change (((p.val)^(e p)+1:ℕ):ZMod M) = 0 at hd
    push_cast at hd
    have neg : (p.val:ZMod M)^(e p) = -1 := eq_neg_of_add_eq_zero_left hd
    have eqn : (u p)^(2 * e p) = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime, Units.val_one]
      rw [mul_comm, pow_mul, neg]
      norm_num
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one eqn).trans (common p p.property))
  let I := U → Fin (A+1)
  let z (x : I) := ∏p : U, (u p)^(x p).val
  let v (x : I) := ∏p : U, p.val^(x p).val
  have bound (x : I) : v x < M := by
    apply lt_of_le_of_lt _ small
    calc
      _ ≤ ∏p : U, p.val^A := Finset.prod_le_prod' (fun p _ => Nat.pow_le_pow_right (prime p p.property).pos (by have := (x p).isLt; omega))
      _ = _ := Finset.prod_attach U (fun p => p^A)
  have evaluate (x : I) : ((z x).val : ZMod M) = (v x : ℕ) := by
    simp [z,v,u]
  have read (x : I) (p : U) : (v x).factorization p.val = (x p).val := by
    dsimp [v]
    rw [Nat.factorization_prod_apply (fun (i : U) _ => (pow_pos (prime i i.property).pos _).ne')]
    have term (i : U) : (i.val^(x i).val).factorization p.val =
        if i=p then (x p).val else 0 := by
      split_ifs with h
      · subst i
        exact Nat.factorization_pow_self (prime p p.property)
      · have ne : i.val ≠ p.val := fun eq => h (Subtype.ext eq)
        simp [(prime i i.property).factorization_pow, ne]
    simp_rw [term]
    simp
  let T := Finset.univ.filter (fun w : (ZMod M)ˣ => w^L=1)
  have maps : Set.MapsTo z (Finset.univ : Finset I) T := by
    intro x _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [z]
    rw [←Finset.prod_pow]
    exact Finset.prod_eq_one (fun p _ => by rw [←pow_mul,mul_comm,pow_mul,root,one_pow])
  have inj : Set.InjOn z (Finset.univ : Finset I) := by
    intro x _ y _ equal
    have he := congrArg Units.val equal
    rw [evaluate,evaluate] at he
    have mo := (ZMod.natCast_eq_natCast_iff ..).mp he
    change v x % M = v y % M at mo
    rw [Nat.mod_eq_of_lt (bound x),Nat.mod_eq_of_lt (bound y)] at mo
    funext p
    exact Fin.ext ((read x p).symm.trans ((congrArg (fun t : ℕ=>t.factorization p.val) mo).trans (read y p)))
  have card := Finset.card_le_card_of_injOn z maps inj
  have top : T.card ≤ L := IsCyclic.card_pow_eq_one_le lp
  exact (Nat.not_le_of_lt room) (by simpa [I] using card.trans top)

#print axioms multiBox
end Erdos1052.MultiSourceBox