import Mathlib

/-! The endpoints of a largest finite matching meet every edge. Only a finite
set of left vertices is needed. The possible right vertices may be infinite. -/
namespace PrimitiveSmooth1052
theorem matchingCover {P : Finset ℕ} {edge : ℕ→ℕ→Prop} {K : ℕ}
    (small : ∀A⊆P,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) → (∀p∈A,edge p (f p)) → A.card≤K) :
    ∃A⊆P,∃E : Finset ℕ,A.card≤K ∧ E.card≤K ∧ ∀p∈P\A,∀r,edge p r → r∈E := by
  classical
  let ok (A : Finset ℕ) := ∃f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) ∧ ∀p∈A,edge p (f p)
  let F:=P.powerset.filter ok
  have empty : (∅:Finset ℕ)∈F := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),id,by simp,by simp⟩
  obtain ⟨A,ha,top⟩:=F.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨asub,f,inj,good⟩:=Finset.mem_filter.mp ha
  have ap:=Finset.mem_powerset.mp asub
  have size:=small A ap f inj good
  refine ⟨A,ap,A.image f,size,(Finset.card_image_le).trans size,?_⟩
  intro p hp r er
  obtain ⟨pp,pa⟩:=Finset.mem_sdiff.mp hp
  by_contra miss
  let g (z : ℕ) := if z=p then r else f z
  have gp : g p=r := by simp [g]
  have ga (z : ℕ) (hz:z∈A) : g z=f z := by
    have ne : z≠p := fun eq=>pa (eq ▸ hz)
    simp [g,ne]
  have cover : insert p A ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset pp ap),g,?_,?_⟩
    · rw [Finset.coe_insert, Set.injOn_insert pa]
      constructor
      · intro a ha b hb eq
        exact inj ha hb (by simpa only [ga a ha,ga b hb] using eq)
      · rintro ⟨a,ha,eq⟩
        have rv : f a=r := by simpa only [ga a ha,gp] using eq
        exact miss (Finset.mem_image.mpr ⟨a,ha,rv⟩)
    · intro a h
      rcases Finset.mem_insert.mp h with eq|ha
      · subst a
        simpa only [gp] using er
      · simpa only [ga a ha] using good a ha
  have h:=top _ cover
  rw [Finset.card_insert_of_notMem pa] at h
  omega

#print axioms matchingCover
end PrimitiveSmooth1052