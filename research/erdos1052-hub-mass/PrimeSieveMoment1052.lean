import PrimeSieveCRT1052

/-! A finite second-moment upper sieve with a uniform boundary error per pair. -/
namespace Erdos1052.PrimeSieve
open Finset

private theorem periodBound {f : ℕ→ℝ} {D : ℕ} {m : ℝ} (dp : 0<D) (mp : 0 ≤ m)
    (per : Function.Periodic f D) (ub : ∀x,f x≤1)
    (total : ∑x∈range D,f x=D*m) (N : ℕ) :
    ∑x∈range N,f x ≤ N*m+D := by
  have mult (k : ℕ) : ∑x∈range (k*D),f x = (k*D:ℕ)*m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,sum_range_add,ih]
      have shift (i : ℕ) : f (k*D+i)=f i := by
        rw [Nat.add_comm]
        exact (per.nsmul k) i
      simp_rw [shift]
      rw [total,Nat.cast_add,add_mul]
  let k := N/D
  let r := N%D
  have eq : k*D+r=N := Nat.div_add_mod' .. 
  have shift (i : ℕ) : f (k*D+i)=f i := by rw [Nat.add_comm]; exact (per.nsmul k) i
  have rem := sum_le_sum (fun i (_ : i∈range r)=>ub i)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at rem
  have rle : (r:ℝ)≤D := by exact_mod_cast (Nat.mod_lt N dp).le
  have kle : ((k*D:ℕ):ℝ)≤N := by exact_mod_cast Nat.div_mul_le_self N D
  conv_lhs => rw [←eq,sum_range_add,mult]
  simp_rw [shift]
  exact add_le_add (mul_le_mul_of_nonneg_right kle mp) (rem.trans rle)

private def both (S T : Finset ℕ) (g : ℕ→ℕ→ℝ) (q x : ℕ) : ℝ :=
  (if q∈S then g q x else 1)*(if q∈T then g q x else 1)

private theorem multiplySignal (S T : Finset ℕ) (g : ℕ→ℕ→ℝ) (x : ℕ) :
    signal (S∪T) (both S T g) x=signal S g x*signal T g x := by
  simp only [signal,both,prod_mul_distrib,←prod_filter]
  congr 1 <;> apply prod_congr _ (fun _ _=>rfl) <;> ext i <;> simp

private theorem absSignal {P : Finset ℕ} {g : ℕ→ℕ→ℝ} (bound : ∀q∈P,∀x,|g q x|≤1) (x : ℕ) :
    |signal P g x|≤1 := by
  simp only [signal,Finset.abs_prod]
  exact (prod_le_prod (fun q _=>abs_nonneg _) (fun q hq=>bound q hq (x%q))).trans_eq (by simp)

theorem correlation {S T : Finset ℕ} {g : ℕ→ℕ→ℝ} {a : ℕ→ℝ} (N : ℕ)
    (pr : ∀q∈S∪T,q.Prime) (non : ∀q∈S,0≤a q)
    (bounds : ∀q∈S∪T,∀x,|g q x|≤1)
    (center : ∀q∈S∪T, ∑i∈range q,g q i=0)
    (variance : ∀q∈S, ∑i∈range q,g q i^2=q*a q) :
    (∑x∈range N,signal S g x*signal T g x) ≤
      N*(if S=T then ∏q∈S,a q else 0)+modulus (S∪T) := by
  classical
  let P := S∪T
  let m := if S=T then ∏q∈S,a q else 0
  have pos : 0 < modulus P := prod_pos (fun q hq=>(pr q hq).pos)
  have mp : 0 ≤ m := by dsimp [m]; split <;> first | exact prod_nonneg non | rfl
  have total : ∑x∈range (modulus P),signal P (both S T g) x = modulus P*m := by
    rw [fullPeriod P pr]
    by_cases eq : S=T
    · subst T
      simp only [P,union_self,m,if_pos rfl,modulus,Nat.cast_prod,←prod_mul_distrib]
      apply prod_congr rfl
      intro q hq
      simpa only [both,if_pos hq,←sq] using variance q hq
    · have diff : ∃q∈P, (q∈S ∧ q∉T) ∨ (q∈T ∧ q∉S) := by
        by_contra! no
        apply eq
        ext q
        constructor
        · intro hs
          exact (no q (mem_union_left _ hs)).1 hs
        · intro ht
          exact (no q (mem_union_right _ ht)).2 ht
      obtain ⟨q,mem,cs⟩ := diff
      simp only [m,if_neg eq,mul_zero]
      apply prod_eq_zero mem
      rcases cs with ⟨yes,no⟩|⟨yes,no⟩ <;> simpa [both,yes,no] using center q mem
  have bound (x : ℕ) : signal P (both S T g) x≤1 := by
    rw [multiplySignal]
    have sa := absSignal (fun q hq=>bounds q (mem_union_left _ hq)) x
    have ta := absSignal (fun q hq=>bounds q (mem_union_right _ hq)) x
    exact (le_abs_self _).trans (by rw [abs_mul]; simpa using mul_le_mul sa ta (abs_nonneg _) zero_le_one)
  simpa only [P,m,multiplySignal] using periodBound pos mp (periodic P (both S T g)) bound total N

#print axioms correlation
end Erdos1052.PrimeSieve
