import PrimeSieveMoment1052

/-! Truncated products of centered sieve weights bound an arbitrary sifted subset. -/
namespace Erdos1052.PrimeSieve
open Finset

def trunc (P : Finset ℕ) (Z : ℕ) := P.powerset.filter (fun S=>modulus S≤Z)
noncomputable def normalizer (P : Finset ℕ) (Z : ℕ) (a : ℕ→ℝ) :=
  ∑S∈trunc P Z,∏q∈S,a q

theorem truncCard (P : Finset ℕ) (pr : ∀q∈P,q.Prime) (Z : ℕ) : (trunc P Z).card≤Z := by
  have sub {S : Finset ℕ} (h : S∈trunc P Z) := mem_powerset.mp (mem_filter.mp h).1
  have iff_mem {S : Finset ℕ} (h : S∈trunc P Z) {q : ℕ} (qp : q.Prime) :
      q∣modulus S ↔ q∈S := by
    constructor
    · intro dv
      obtain ⟨r,rm,rd⟩ := (qp.prime.dvd_finsetProd_iff id).mp dv
      exact (Nat.prime_dvd_prime_iff_eq qp (pr r (sub h rm))).mp rd ▸ rm
    · intro qm
      exact dvd_prod_of_mem id qm
  have inc : (trunc P Z).image modulus ⊆ Icc 1 Z := by
    intro x h
    obtain ⟨S,s,rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr ⟨prod_pos (fun q qm=>(pr q (sub s qm)).pos),(mem_filter.mp s).2⟩
  have inj : Set.InjOn modulus (trunc P Z:Set (Finset ℕ)) := by
    intro A hA B hB eq
    ext q
    by_cases qp : q.Prime
    · rw [←iff_mem hA qp,eq,iff_mem hB qp]
    · exact ⟨fun h=>False.elim (qp (pr q (sub hA h))),fun h=>False.elim (qp (pr q (sub hB h)))⟩
  have size := card_le_card inc
  simpa [card_image_of_injOn inj] using size

private theorem periodLe {P : Finset ℕ} (pr : ∀q∈P,q.Prime) {S T : Finset ℕ} {Z : ℕ}
    (s : S∈trunc P Z) (t : T∈trunc P Z) : modulus (S∪T)≤Z^2 := by
  have tp := mem_powerset.mp (mem_filter.mp t).1
  have h := prod_le_prod_of_subset_of_one_le (sdiff_subset (s:=T) (t:=S))
    (f:=id) (fun _ _=>Nat.zero_le _) (fun q qt _=>(pr q (tp qt)).one_le)
  change (∏q∈T\S,q) ≤ modulus T at h
  have eq : S∪T=S∪(T\S) := by ext q; simp
  rw [eq,modulus,prod_union (by exact disjoint_sdiff_self_right)]
  exact (Nat.mul_le_mul ((mem_filter.mp s).2) (h.trans (mem_filter.mp t).2)).trans_eq (sq _).symm

theorem finiteSieve {P W : Finset ℕ} {N Z : ℕ} {g : ℕ→ℕ→ℝ} {a : ℕ→ℝ}
    (pr : ∀q∈P,q.Prime) (non : ∀q∈P,0≤a q)
    (bounds : ∀q∈P,∀x,|g q x|≤1) (center : ∀q∈P, ∑i∈range q,g q i=0)
    (variance : ∀q∈P, ∑i∈range q,g q i^2=q*a q)
    (inside : W⊆range N) (allowed : ∀x∈W,∀q∈P,g q (x%q)=a q) :
    (W.card:ℝ)*(normalizer P Z a)^2 ≤ N*normalizer P Z a + (Z:ℝ)^4 := by
  classical
  let U := trunc P Z
  let F (x : ℕ) := ∑S∈U,signal S g x
  let G := normalizer P Z a
  have inc {S : Finset ℕ} (hs : S∈U) : S⊆P := mem_powerset.mp (mem_filter.mp hs).1
  have surv (x : ℕ) (hx : x∈W) : F x=G := by
    apply sum_congr rfl
    intro S hs
    exact prod_congr rfl (fun q hq=>allowed x hx q (inc hs hq))
  have lower : (W.card:ℝ)*G^2 ≤ ∑x∈range N,F x^2 := by
    calc
      _ = ∑x∈W,G^2 := by simp
      _ = ∑x∈W,F x^2 := sum_congr rfl (fun x hx=>by rw [surv x hx])
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inside (fun _ _ _=>sq_nonneg _)
  have pair (S : Finset ℕ) (hs : S∈U) (T : Finset ℕ) (ht : T∈U) :
      (∑x∈range N,signal S g x*signal T g x) ≤
      N*(if S=T then ∏q∈S,a q else 0)+(Z:ℝ)^2 := by
    have psub := union_subset (inc hs) (inc ht)
    have h := correlation N (fun q hq=>pr q (psub hq)) (fun q hq=>non q (inc hs hq))
      (fun q hq=>bounds q (psub hq)) (fun q hq=>center q (psub hq)) (fun q hq=>variance q (inc hs hq))
    have per : (modulus (S∪T):ℝ)≤(Z:ℝ)^2 := by exact_mod_cast periodLe pr hs ht
    linarith only [h,per]
  let c (S T : Finset ℕ) (x : ℕ) := signal S g x*signal T g x
  have expand (x : ℕ) : F x^2=∑S∈U,∑T∈U,c S T x := by simp [F,c,pow_two,mul_sum,mul_comm]
  have total : (∑x∈range N,F x^2) = ∑S∈U,∑T∈U,∑x∈range N,c S T x := by
    simp_rw [expand]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _=>sum_comm)
  rw [total] at lower
  have upper := sum_le_sum (fun S hs=>sum_le_sum (pair S hs))
  have row (S : Finset ℕ) (hs : S∈U) :
      (∑T∈U,((N:ℝ)*(if S=T then ∏q∈S,a q else 0)+(Z:ℝ)^2)) =
        N*(∏q∈S,a q)+U.card*(Z:ℝ)^2 := by
    rw [sum_add_distrib,←mul_sum]
    simp [hs]
  rw [sum_congr rfl row,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at upper
  have card : (U.card:ℝ)≤Z := by exact_mod_cast truncCard P pr Z
  have err : (U.card:ℝ)*(U.card*(Z:ℝ)^2)≤(Z:ℝ)^4 := by
    calc
      _ ≤ (Z:ℝ)*(Z*(Z:ℝ)^2) := by gcongr
      _ = _ := by ring
  change (W.card:ℝ)*G^2≤N*G+(Z:ℝ)^4
  change _ ≤ (N:ℝ)*G+_ at upper
  change _ ≤ ∑S∈U,∑T∈U,∑x∈range N,signal S g x*signal T g x at lower
  linarith only [lower,upper,err]

#print axioms finiteSieve
end Erdos1052.PrimeSieve
