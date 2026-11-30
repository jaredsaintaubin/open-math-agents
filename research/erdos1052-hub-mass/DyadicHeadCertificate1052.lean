import DyadicHeadLimit1052

/-! An independently checkable transition between finite lists of possible heads. -/
namespace Erdos1052.RepeatedMassSieve.Dyadic
open Finset FablePrefixGap1052 SeventyNine

structure RowData where
  head : List ℕ
  keep : List ℕ
  composite : List (ℕ × ℕ)
  deriving DecidableEq, Repr

def hit (n X : ℕ) (states : List (List ℕ)) :=
  ∃s∈states,s.toFinset=windowHead n X

def admissibleValue (X : ℕ) (row : RowData) (p : ℕ) : Bool :=
  decide (p≤X ∨ 2*X<p ∨ p∈row.keep) ||
    row.composite.any (fun w=>decide (w.1=p ∧ 1<w.2 ∧ w.2<p ∧ w.2∣p))

def survives (X : ℕ) (s : List ℕ) : Bool :=
  compatible s [] && decide ((2*(marginScale:ℚ)-1)/marginScale <
    bareUpper X s.toFinset (possibleFree s s).toFinset)

theorem free_eq (s : List ℕ) : (possibleFree s s).toFinset=freeHead s.toFinset := by
  ext q
  simp only [possibleFree,freeHead,List.mem_toFinset,List.mem_filter,List.all_eq_true,
    decide_eq_true_eq,Finset.mem_filter]

def verifies (X : ℕ) (next : List (List ℕ)) (row : RowData) : Bool :=
  (newValues X row.head).all (admissibleValue X row) &&
    row.keep.sublists.all (fun t=> !survives (2*X) (row.head++t) || decide (row.head++t∈next))

theorem step {n X : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hi : ∀r∈repeats n,X<r)
    (near : (2*(marginScale:ℚ)-1)/marginScale <
      bareUpper (2*X) (windowHead n (2*X)) (freeHead (windowHead n (2*X))))
    (rows : List RowData) (next : List (List ℕ)) (checked : rows.all (verifies X next)=true)
    (old : hit n X (rows.map RowData.head)) : hit n (2*X) next := by
  classical
  obtain ⟨s,mem,hs⟩ := old
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp mem
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked row hr)
  have allowed (p : ℕ) (sp : p∈simples n) (lo : X<p) (le : p≤2*X) : p∈row.keep := by
    have h := List.all_eq_true.mp left p (newValues_complete hn hs hi sp lo le)
    simp only [admissibleValue,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at h
    rcases h with (h|h|h)|⟨w,_,eq,one,lt,dv⟩
    · omega
    · omega
    · exact h
    · have pp := (simple_prime sp).1
      exact ((Nat.dvd_prime pp).mp dv).elim (by omega) (by omega)
  let T := row.keep.filter (fun p=>decide (p∈windowHead n (2*X) ∧ X<p))
  have sub : T∈row.keep.sublists := List.mem_sublists.mpr List.filter_sublist
  have eq : (row.head++T).toFinset=windowHead n (2*X) := by
    ext p
    simp only [List.toFinset_append,Finset.mem_union,hs,List.mem_toFinset,List.mem_filter,
      decide_eq_true_eq,T,windowHead,Finset.mem_filter]
    constructor
    · rintro (⟨hp,le⟩|⟨_,⟨hp,le⟩,_⟩)
      · exact ⟨hp,by omega⟩
      · exact ⟨hp,le⟩
    · rintro ⟨hp,le⟩
      by_cases early : p≤X
      · exact Or.inl ⟨hp,early⟩
      · have lo : X<p := by omega
        exact Or.inr ⟨allowed p hp lo le,⟨hp,le⟩,lo⟩
  have cond : survives (2*X) (row.head++T)=true := by
    simp only [survives,Bool.and_eq_true,decide_eq_true_eq,free_eq,eq]
    refine ⟨compatible_of_simple hn ?_ (by simp),near⟩
    intro p hp
    have inside := List.mem_toFinset.mpr hp
    rw [eq] at inside
    exact (mem_filter.mp inside).1
  refine ⟨row.head++T,?_,eq⟩
  have ok := List.all_eq_true.mp right T sub
  simpa only [cond,Bool.not_true,Bool.false_or,decide_eq_true_eq] using ok

#print axioms step
end Erdos1052.RepeatedMassSieve.Dyadic

