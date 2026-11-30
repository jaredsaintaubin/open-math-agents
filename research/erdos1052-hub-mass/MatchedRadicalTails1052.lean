import PolynomialRadicalCount1052
import ReciprocalIndexBound1052

/-! Inside any bounded matching of primitive recipients, repeated bases with
a sufficiently small radical relative to the base have uniform reciprocal tails.
The only Diophantine input is the quantitative uniform cyclotomic count. -/
namespace PrimitiveSmooth1052

theorem matchedRadicalTail (poly : polynomialCyclotomicCount) (K : ℕ) :
    ∃C d : ℕ,∀{n : ℕ},Erdos1052.IsUnitaryPerfect n → ∀P⊆repeatedSources n,
      (∀A⊆P,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) → (∀p∈A,fullEdge n p (f p)) → A.card≤K) →
      ∀u : ℕ,0<u → (∀p∈P,u^2≤p ∧ (radicalHeight (2*n.factorization p)+1)^d≤p) →
      (∑p∈P,(p:ℝ)⁻¹)≤(C:ℝ)/u := by
  classical
  obtain ⟨C,b,cnt⟩:=countRadicalCutoff poly K
  refine ⟨K+2*C,2*(b+2),?_⟩
  intro n hn P pr matchcap u up high
  obtain ⟨A,ap,E,ak,ek,cov⟩:=matchingCover matchcap
  let V:=P\A
  let f (p : ℕ):=radicalHeight (2*n.factorization p)
  have sub : V⊆P := Finset.sdiff_subset
  have num (t : ℕ) : (V.filter (fun p=>f p=t)).card≤C*(t+1)^b := by
    let F:=V.filter (fun p=>f p=t)
    have vs : F⊆V := Finset.filter_subset _ _
    exact cnt hn E F ek ((vs.trans sub).trans pr) (fun p hp r edge=>cov p (vs hp) r edge)
      t (fun p hp=>(Finset.mem_filter.mp hp).2.le)
  have tail:=reciprocalByIndex V f C b u up num (fun p hp=>high p (sub hp))
  have small (p : ℕ) (hp:p∈A) : (p:ℝ)⁻¹≤(u:ℝ)⁻¹ := by
    have uu : u≤u^2 := Nat.le_self_pow (by decide) u
    have pu:=uu.trans (high p (ap hp)).1
    exact inv_anti₀ (Nat.cast_pos.mpr up) (by exact_mod_cast pu)
  have sa:=Finset.sum_le_sum small
  rw [Finset.sum_const,nsmul_eq_mul] at sa
  have a : (A.card:ℝ)≤K := by exact_mod_cast ak
  have sa':=(sa.trans (mul_le_mul_of_nonneg_right a (by positivity)))
  have eq:=Finset.sum_sdiff ap (f:=fun p : ℕ=>(p:ℝ)⁻¹)
  change (∑p∈P\A,(p:ℝ)⁻¹)≤2*(C:ℝ)/u at tail
  rw [←eq]
  push_cast
  simp only [div_eq_mul_inv]
  simp only [div_eq_mul_inv] at tail
  linarith only [sa',tail]

#print axioms matchedRadicalTail
end PrimitiveSmooth1052