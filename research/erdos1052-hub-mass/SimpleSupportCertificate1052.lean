import SimpleSupportCover1052
import TrialPrime1052

/-! A certificate for a bound on the product of prime factors of exponent one.
Each row gives one possible prime and smaller primes forced by its successor. -/
namespace Erdos1052.RepeatedMassSieve.SeventyNine
open Finset FablePrefixGap1052 FableTwoModFour1052

def SimpleList (n : ℕ) (xs : List ℕ) := ∀q∈xs,q∈simples n

def derives (X : ℕ) (known : List ℕ) : List ℕ → Bool
  | [] => true
  | q::rest => (Erdos1052.TrialPrime.check q && decide (q≠2 ∧ q≤X ∧ q≤65536)) &&
      known.any (fun p=>decide (q∣p+1)) && derives X (q::known) rest

theorem derives_sound {n X : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (high : ∀r∈repeats n,X<r) (known extra : List ℕ) (base : SimpleList n known)
    (cert : derives X known extra=true) : SimpleList n extra := by
  induction extra generalizing known with
  | nil => simp [SimpleList]
  | cons q xs ih =>
    simp only [derives,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at cert
    obtain ⟨⟨⟨check,odd,le,small⟩,p,hp,dv⟩,rest⟩ := cert
    have prime := Erdos1052.TrialPrime.prime_of_check small check
    have qm := odd_prime_mem hn prime odd (dv.trans (simple_succ_dvd hn (base p hp)))
    have ss : q∈simples n := by
      refine mem_simples.mpr ⟨qm,odd,?_⟩
      by_contra ne
      exact (not_lt_of_ge le) (high q (mem_repeats.mpr ⟨qm,odd,ne⟩))
    have further := ih (q::known) (fun r hr=>(List.mem_cons.mp hr).elim (fun eq=>eq ▸ ss) (base r)) rest
    exact fun r hr=>(List.mem_cons.mp hr).elim (fun eq=>eq ▸ ss) (further r)

structure Row where
  p : ℕ
  extra : List ℕ
  deriving DecidableEq, Repr

def rowList (row : Row) (must : List ℕ) : List ℕ := (row.p :: row.extra ++ must).eraseDups

def compatible (xs ban : List ℕ) : Bool :=
  ban.all (fun q=>decide (q∉xs)) &&
  xs.all (fun r=>
    let suppliers := xs.filter (fun p=>decide (r∣p+1))
    suppliers.all (fun p=>suppliers.all (fun q=>decide (p=q)))) &&
  decide ((∏q∈xs.toFinset,(1+1/(q:ℚ)))≤2)

theorem compatible_of_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {xs ban : List ℕ} (hs : SimpleList n xs) (no : ∀q∈ban,q∉simples n) :
    compatible xs ban=true := by
  simp only [compatible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨fun q hq hx=>no q hq (hs q hx),?_⟩,?_⟩
  · intro r hr p hp q hq
    have hp' := List.mem_filter.mp hp
    have hq' := List.mem_filter.mp hq
    exact simple_parent_unique hn (hs r hr) (hs p hp'.1) (hs q hq'.1)
      (of_decide_eq_true hp'.2) (of_decide_eq_true hq'.2)
  · exact simples_prod_le_two hn (fun q hq=>hs q (List.mem_toFinset.mp hq))

def survivors (rows : List Row) (must ban : List ℕ) : List ℕ :=
  (rows.filter (fun row=>compatible (rowList row must) ban)).map Row.p

theorem survivors_cover {n X : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (high : ∀r∈repeats n,X<r) (rows : List Row)
    (cover : Covers n X (rows.map Row.p))
    (verified : rows.all (fun row=>derives X [row.p] row.extra)=true)
    (must ban : List ℕ) (yes : SimpleList n must) (no : ∀q∈ban,q∉simples n) :
    Covers n X (survivors rows must ban) := by
  intro p hp le
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp (cover p hp le)
  have ex := derives_sound hn high [row.p] row.extra (by simpa [SimpleList] using hp)
    (List.all_eq_true.mp verified row hr)
  have allS : SimpleList n (rowList row must) := by
    intro q hq
    simp only [rowList,List.mem_eraseDups,List.mem_cons,List.mem_append] at hq
    exact hq.elim (fun h=>h.elim (fun eq=>eq ▸ hp) (ex q)) (yes q)
  exact List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨hr,compatible_of_simple hn allS no⟩,rfl⟩

def adjusted (X p : ℕ) : ℚ := (1+1/(p:ℚ))*pathWeight X

def upperValue (X : ℕ) (xs : List ℕ) : ℚ :=
    (∏q∈xs.toFinset,adjusted X q)*(((X:ℚ)+1)/((X:ℚ)-3))*(65537/65536)

theorem headBound {n X : ℕ} (xp : 4≤X) (xs : List ℕ) (hc : Covers n X xs) :
    upperValue X (windowHead n X).toList ≤ upperValue X xs := by
  have sub : windowHead n X⊆xs.toFinset := by
    intro q hq
    exact List.mem_toFinset.mpr (hc q (mem_filter.mp hq).1 (mem_filter.mp hq).2)
  have one (q : ℕ) : 1≤adjusted X q := by
    have step : (1:ℚ)≤1+1/(q:ℚ) := by linarith [show (0:ℚ)≤1/(q:ℚ) by positivity]
    have den : (0:ℚ)<(X:ℚ)-1 := by exact_mod_cast (by omega : 0<(X:ℤ)-1)
    have path : 1≤pathWeight X := (le_div_iff₀ den).mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le step path
  have w := prod_le_prod_of_subset_of_one_le sub (fun q _=>zero_le_one.trans (one q)) (fun q _ _=>one q)
  have mer : (0:ℚ)≤((X:ℚ)+1)/((X:ℚ)-3) := div_nonneg (by positivity) (by exact_mod_cast (by omega : 0≤(X:ℤ)-3))
  simpa only [upperValue,Finset.toList_toFinset] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w mer) (by norm_num : (0:ℚ)≤65537/65536)

#print axioms survivors_cover
#print axioms headBound
end Erdos1052.RepeatedMassSieve.SeventyNine

