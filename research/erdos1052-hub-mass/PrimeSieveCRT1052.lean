import Mathlib

/-! Exact orthogonality of products of centered local sieve weights over a full period. -/
namespace Erdos1052.PrimeSieve

def modulus (U : Finset ℕ) := ∏q∈U,q
noncomputable def signal (U : Finset ℕ) (g : ℕ→ℕ→ℝ) (x : ℕ) := ∏q∈U,g q (x%q)

private def coordinates (U : Finset ℕ) (prime : ∀q∈U,q.Prime) (x : Fin (modulus U)) :
    (i : U) → Fin (i:ℕ) := fun i=>⟨x.val % i.val,Nat.mod_lt _ (prime i i.property).pos⟩

private theorem coordBij (U : Finset ℕ) (prime : ∀q∈U,q.Prime) :
    Function.Bijective (coordinates U prime) := by
  classical
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro y
    let a (q : ℕ) := if h : q∈U then (y ⟨q,h⟩).val else 0
    have nz (q : ℕ) (hq : q∈U) := (prime q hq).ne_zero
    have cop : Set.Pairwise (U:Set ℕ) Nat.Coprime := by
      intro q hq r hr ne
      exact (Nat.coprime_primes (prime q hq) (prime r hr)).mpr ne
    let w := Nat.chineseRemainderOfFinset a id U nz cop
    refine ⟨⟨w.val,Nat.chineseRemainderOfFinset_lt_prod a id nz cop⟩,?_⟩
    funext i
    apply Fin.ext
    have eq := w.property i i.property
    change w.val%i.val=a i.val%i.val at eq
    rw [show a i.val=(y i).val by simp [a,i.property],Nat.mod_eq_of_lt (y i).isLt] at eq
    exact eq
  · simp only [Fintype.card_fin,Fintype.card_pi]
    exact (Finset.prod_attach U id).symm

theorem fullPeriod (U : Finset ℕ) (prime : ∀q∈U,q.Prime) (g : ℕ→ℕ→ℝ) :
    (∑x∈Finset.range (modulus U),signal U g x) = ∏q∈U,∑i∈Finset.range q,g q i := by
  classical
  let e := Equiv.ofBijective _ (coordBij U prime)
  let f (y : (i : U) → Fin (i:ℕ)) := ∏i : U,g i (y i)
  have row (x : Fin (modulus U)) : signal U g x.val=f (e x) :=
    (Finset.prod_attach U (fun q=>g q (x.val%q))).symm
  rw [←Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑x : Fin (modulus U), f (e x) := Finset.sum_congr rfl (fun x _=>row x)
    _ = ∑y, f y := e.sum_comp f
    _ = ∏i : U, ∑y : Fin (i:ℕ),g i y := (Fintype.prod_sum (fun (i : U) (y : Fin (i:ℕ))=>g i y)).symm
    _ = _ := by simp_rw [Fin.sum_univ_eq_sum_range]; exact Finset.prod_attach U (fun q : ℕ=>∑i∈Finset.range q,g q i)

theorem periodic (U : Finset ℕ) (g : ℕ→ℕ→ℝ) :
    Function.Periodic (signal U g) (modulus U) := by
  intro x
  apply Finset.prod_congr rfl
  intro q hq
  have dv : q∣modulus U := Finset.dvd_prod_of_mem id hq
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,add_zero,Nat.mod_mod]

#print axioms fullPeriod
end Erdos1052.PrimeSieve
