import PrimeSieveSecond1052
import PrimeSieveLog1052

/-! Truncation of the finite Euler product using the first logarithmic moment. -/
namespace Erdos1052.PrimeSieve
open Finset

private theorem moment {P : Finset ℕ} {a L : ℕ→ℝ}
    (non : ∀q∈P,0≤a q ∧ 0≤L q) :
    (∑S∈P.powerset,(∏q∈S,a q)*(∑q∈S,L q)) =
      (∏q∈P,(1+a q))*(∑q∈P,a q/(1+a q)*L q) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P fresh ih =>
    have rest := fun q hq=>non q (mem_insert_of_mem hq)
    have np := non p (mem_insert_self ..)
    have den : 1+a p≠0 := by linarith only [np.1]
    let W (S : Finset ℕ) := ∏q∈S,a q
    let F (S : Finset ℕ) := W S * ∑q∈S,L q
    have row (S : Finset ℕ) (hs : S∈P.powerset) :
        F (insert p S)=a p*F S+(a p*L p)*W S := by
      have no := notMem_mono (mem_powerset.mp hs) fresh
      dsimp [F,W]
      rw [prod_insert no,sum_insert no]
      ring
    change (∑S∈(insert p P).powerset,F S)=_
    rw [sum_powerset_insert fresh,sum_congr rfl row,sum_add_distrib,←mul_sum,←mul_sum,
      prod_insert fresh,sum_insert fresh]
    have m := ih rest
    change (∑S∈P.powerset,F S)=_ at m
    have prod : (∑S∈P.powerset,W S)=∏q∈P,(1+a q) := (prod_one_add P).symm
    rw [m,prod]
    field_simp
    ring

/-- The restriction to index products at most Z keeps at least one half of
the full mass whenever the average logarithmic cost is at most log Z / 2. -/
theorem halfNormalizer {P : Finset ℕ} {Z : ℕ} {a : ℕ→ℝ}
    (zp : 1<Z) (pr : ∀q∈P,q.Prime) (non : ∀q∈P,0≤a q)
    (cost : 2*∑q∈P,a q/(1+a q)*Real.log q ≤ Real.log Z) :
    (∏q∈P,(1+a q)) ≤ 2*normalizer P Z a := by
  classical
  let W (S : Finset ℕ) := ∏q∈S,a q
  let A := ∏q∈P,(1+a q)
  let T := trunc P Z
  let B := P.powerset\T
  have sub : T⊆P.powerset := filter_subset _ _
  have wp (S : Finset ℕ) (hs : S∈P.powerset) : 0≤W S :=
    prod_nonneg (fun q hq=>non q (mem_powerset.mp hs hq))
  have logd (S : Finset ℕ) (hs : S∈P.powerset) :
      Real.log (modulus S)=∑q∈S,Real.log q := by
    simp only [modulus,Nat.cast_prod]
    exact Real.log_prod (fun q hq=>(Nat.cast_pos.mpr (pr q (mem_powerset.mp hs hq)).pos : 0<(q:ℝ)).ne')
  have loss := sum_le_sum (s:=B) (fun S hs=>show W S*Real.log Z ≤ W S*∑q∈S,Real.log q by
    obtain ⟨all,no⟩ := mem_sdiff.mp hs
    have gt : Z < modulus S := by by_contra! le; exact no (mem_filter.mpr ⟨all,le⟩)
    rw [←logd S all]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast gt.le)) (wp S all))
  rw [←sum_mul] at loss
  have lo := sum_le_sum_of_subset_of_nonneg (f:=fun S=>W S*(∑q∈S,Real.log q))
    (sdiff_subset (s:=P.powerset) (t:=T)) (fun S hs _=>mul_nonneg (wp S hs)
      (sum_nonneg (fun q hq=>Real.log_nonneg (by exact_mod_cast (pr q (mem_powerset.mp hs hq)).one_le))))
  have m := moment (L:=fun q : ℕ=>Real.log q) (fun q hq=>
    And.intro (non q hq) (Real.log_nonneg (by exact_mod_cast (pr q hq).one_le)))
  change (∑S∈P.powerset,W S*(∑q∈S,Real.log q))=A*_ at m
  rw [m] at lo
  have pos : 0≤A := prod_nonneg (fun q hq=>by have := non q hq; linarith)
  have full : (∑S∈P.powerset,W S)=A := (prod_one_add P).symm
  have split := sum_sdiff sub (f:=W)
  change (∑S∈B,W S)+normalizer P Z a=_ at split
  rw [full] at split
  have lp := Real.log_pos (by exact_mod_cast zp : 1<(Z:ℝ))
  change A≤2*normalizer P Z a
  apply le_of_mul_le_mul_right (a:=Real.log Z) _ lp
  have bound := mul_le_mul_of_nonneg_left cost pos
  change _ ≤ ∑S∈B,W S*∑q∈S,Real.log q at loss
  change (∑S∈B,W S*∑q∈S,Real.log q)≤_ at lo
  nlinarith only [loss,lo,bound,congrArg (·*Real.log Z) split]

#print axioms halfNormalizer
end Erdos1052.PrimeSieve
