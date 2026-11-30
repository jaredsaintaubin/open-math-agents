import FableSieveTail1052
import RemainingMass1052
import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4
import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5

/-! Cyclotomic supply at a saturated scale (Erdős problem 1052).

`FableSieveTail1052` reduces H2 of reduction R2.H1.R3.H2.R1.H1.R3 to the
saturated scales. At a saturated scale `j` many odd primes `q ≤ 2^(j/4)` are
tall: `2^j < q * v_q(n) * (j+1)^3`. This file adds the exact arithmetic of
the components `q^(v_q(n)) + 1` and a bound `K` on the full-order matchings.

Results of this file.
* `hubRoom`: sources below `2^w` with all full-order recipients in a set of
  at most `J` primes. If their doubled exponents divide `L` and
  `L < (A+1)^u`, at most `(u-1) * J` sources exist. The side `A` is limited
  only by the least exponent. No source needs a small recipient.
* `hubSize`: more than `u * J` such sources with one common full-order
  recipient `r` force `(A+1)^(u+1) ≤ r - 1`.
* `hub_of_many`, `saturatedHub`, `hitSaturatedHub`: a saturated scale has a
  prime `r` of `n` that is the full-order recipient of many tall primes. Its
  exponent is at least their number, and `r` exceeds a power of the window.

The files `FableSaturatedSupply1052Count`, `...Bridge`, `...Mass` and
`...Matveev` contain the counts, the reductions of H2 and the corollary under
Matveev's bound.

The matching bound is a hypothesis of each theorem. This file does not prove
it. It does not prove H2. -/

namespace FableSaturatedSupply1052
open PrimitiveSmooth1052 FableSieveTail1052

/-- The doubled exponent of a source divides the predecessor of a full-order recipient. -/
theorem edge_dvd_pred {n p r : ℕ} (edge : fullEdge n p r) : 2*n.factorization p∣r-1 := by
  have rp := Nat.prime_of_mem_primeFactors edge.1
  let : Fact r.Prime := ⟨rp⟩
  have ep : n.factorization p≠0 := by
    intro z
    have dv := edge.2.2.1
    rw [z,pow_zero] at dv
    exact edge.2.1 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)
  have nr : ¬r∣p := fun h=>rp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self p ep))).mp edge.2.2.1)
  rw [←edge.2.2.2]
  exact ZMod.orderOf_dvd_card_sub_one (fun z=>nr ((ZMod.natCast_eq_zero_iff ..).mp z))

/-- A linear bound for the binary logarithm at `θ` holds at each larger argument. -/
theorem logMargin {c θ e : ℕ} (hθ : 2*(c*(Nat.log 2 (2*θ)+1))≤θ) (θp : 0<θ) (le : θ≤e) :
    c*(Nat.log 2 (2*e)+1) < e := by
  have lt₀ : 2*θ<2^(Nat.log 2 (2*θ)+1) := Nat.lt_pow_succ_log_self (by decide) _
  have base : 2*(c*(Nat.log 2 (2*θ)+1)) < 2^(Nat.log 2 (2*θ)) := by
    rw [pow_succ] at lt₀
    omega
  have step : ∀d : ℕ,2*(c*(Nat.log 2 (2*θ)+d+1)) < 2^(Nat.log 2 (2*θ)+d) := by
    intro d
    induction d with
    | zero => simpa using base
    | succ d ih =>
      rw [show Nat.log 2 (2*θ)+(d+1)=(Nat.log 2 (2*θ)+d)+1 by omega,pow_succ]
      have grow : c*(Nat.log 2 (2*θ)+d+1+1) ≤ 2*(c*(Nat.log 2 (2*θ)+d+1)) := by
        rw [←Nat.mul_assoc,Nat.mul_comm 2 c,Nat.mul_assoc]
        exact Nat.mul_le_mul_left c (by omega)
      omega
  have mono : Nat.log 2 (2*θ)≤Nat.log 2 (2*e) := Nat.log_mono_right (by omega)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le mono
  have low : 2^(Nat.log 2 (2*e))≤2*e := Nat.pow_log_le_self 2 (by omega)
  have top := step d
  rw [←hd] at top
  omega

/-- **The room at a set of permitted recipients.** The sources of `W` are at most `2^w`.
Their exponents are at least `θ`. Their full-order recipients lie in `E`. If the doubled
exponents divide `L` and `L < (A+1)^u`, then `W` has at most `(u-1) * J` members. -/
theorem hubRoom {n J u A w θ L : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (W E : Finset ℕ) (mem : W⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈W,∀r,fullEdge n p r → r∈E)
    (small : ∀p∈W,p≤2^w) (tall : ∀p∈W,θ≤n.factorization p)
    (lp : 0<L) (common : ∀p∈W,2*n.factorization p∣L) (room : L<(A+1)^u)
    (margin : ∀e : ℕ,θ≤e → 8*(Nat.log 2 (2*e)+1)*J*(w*(A*u)) < e) :
    W.card ≤ (u-1)*J := by
  classical
  have up : 0<u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · rw [pow_zero] at room
      omega
    · exact h
  let e := fun p=>n.factorization p
  have prime (x : ℕ) (hx : x∈W) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1
  have pos (x : ℕ) (hx : x∈W) : 0<e x := (prime x hx).factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1)
  have pick (p : ℕ) (hp : p∈W) : ∃s k : ℕ,s∈E ∧ s.Prime ∧ s≠2 ∧ 0<k ∧ s^k∣p^(e p)+1 ∧
      p^(e p)≤(s^k)^(8*(Nat.log 2 (2*e p)+1)*J) := by
    have pos2 : 0<2*e p := by have := pos p hp; omega
    have density : e p≤(Nat.log 2 (2*e p)+1)*(2*e p).totient :=
      (show e p≤2*e p by omega).trans (Erdos1052.MixedBox.totientLoss pos2)
    obtain ⟨s,hs,sp,nt,k,kp,dv,sz⟩ :=
      Erdos1052.MixedBox.heavyRecipient hn (mem hp) E cap (closed p hp) density
    exact ⟨s,k,hs,sp,nt,kp,dv,sz⟩
  choose! s k spec using pick
  have fiber : ∀c∈W.image s,(W.filter (fun p=>s p=c)).card ≤ u-1 := by
    intro c _
    by_contra! big
    have big' : u≤(W.filter (fun p=>s p=c)).card := by omega
    obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq big'
    have inW (p : ℕ) (hp : p∈U) : p∈W := (Finset.mem_filter.mp (sub hp)).1
    have sEq (p : ℕ) (hp : p∈U) : s p=c := (Finset.mem_filter.mp (sub hp)).2
    have non : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p₀,h₀,least⟩ := U.exists_min_image k non
    have w₀ := inW p₀ h₀
    have cp : c.Prime := by have h := (spec p₀ w₀).2.1; rwa [sEq p₀ h₀] at h
    have c2 : c≠2 := by have h := (spec p₀ w₀).2.2.1; rwa [sEq p₀ h₀] at h
    have dvd (p : ℕ) (hp : p∈U) : c^(k p₀)∣p^(e p)+1 := by
      have h := (spec p (inW p hp)).2.2.2.2.1
      rw [sEq p hp] at h
      exact (pow_dvd_pow c (least p hp)).trans h
    have box := Erdos1052.MultiSourceBox.multiBox (r:=c) (k:=k p₀) (L:=L) (A:=A) U e
      (fun p hp=>prime p (inW p hp)) cp c2 (spec p₀ w₀).2.2.2.1 lp
      (fun p hp=>pos p (inW p hp)) dvd (fun p hp=>common p (inW p hp)) (by rw [card]; exact room)
    have prod : (∏p∈U,p^A) ≤ 2^(w*(A*u)) := calc
      (∏p∈U,p^A) ≤ ∏p∈U,(2^w)^A :=
        Finset.prod_le_prod' (fun p hp=>Nat.pow_le_pow_left (small p (inW p hp)) A)
      _ = 2^(w*(A*u)) := by rw [Finset.prod_const,card,←pow_mul,←pow_mul]
    have size := (spec p₀ w₀).2.2.2.2.2
    rw [sEq p₀ h₀] at size
    have two : 2^(e p₀) ≤ 2^(w*(A*u)*(8*(Nat.log 2 (2*e p₀)+1)*J)) := calc
      2^(e p₀) ≤ p₀^(e p₀) := Nat.pow_le_pow_left (prime p₀ w₀).two_le _
      _ ≤ (c^(k p₀))^(8*(Nat.log 2 (2*e p₀)+1)*J) := size
      _ ≤ (2^(w*(A*u)))^(8*(Nat.log 2 (2*e p₀)+1)*J) := Nat.pow_le_pow_left (box.trans prod) _
      _ = _ := (pow_mul ..).symm
    have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp two
    have lt := margin (e p₀) (tall p₀ w₀)
    exact absurd (le.trans_eq (Nat.mul_comm _ _)) (Nat.not_le_of_lt lt)
  have total := Finset.card_le_mul_card_image (f:=s) W (u-1) fiber
  have img : (W.image s).card≤J :=
    (Finset.card_le_card (Finset.image_subset_iff.mpr (fun p hp=>(spec p hp).1))).trans cap
  exact total.trans (Nat.mul_le_mul_left _ img)

/-- **The size of a common recipient.** More than `u * J` sources as in `hubRoom` with
one common full-order recipient `r` force `(A+1)^(u+1) ≤ r - 1`. -/
theorem hubSize {n J u A w θ r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (W E : Finset ℕ) (mem : W⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈W,∀s,fullEdge n p s → s∈E)
    (small : ∀p∈W,p≤2^w) (tall : ∀p∈W,θ≤n.factorization p)
    (edge : ∀p∈W,fullEdge n p r) (many : u*J<W.card)
    (margin : ∀e : ℕ,θ≤e → 8*(Nat.log 2 (2*e)+1)*J*(w*(A*(u+1))) < e) :
    (A+1)^(u+1) ≤ r-1 := by
  by_contra! room
  obtain ⟨p₀,h₀⟩ : W.Nonempty := Finset.card_pos.mp (by omega)
  have rp := Nat.prime_of_mem_primeFactors (edge p₀ h₀).1
  have lp : 0<r-1 := by have := rp.two_le; omega
  have bound := hubRoom hn W E mem cap closed small tall lp
    (fun p hp=>edge_dvd_pred (edge p hp)) room margin
  rw [Nat.add_sub_cancel] at bound
  omega

/-- The tall primes of the window `2^(j/4)` at the scale `j`. -/
def tallSet (n j : ℕ) : Finset ℕ :=
  (Nat.primesLE (2^(j/4))).filter (fun q=>q≠2 ∧ 2^j<q*n.factorization q*(j+1)^3)

/-- Each tall prime at the scale `j` has at least this exponent. -/
def floorExp (j : ℕ) : ℕ := 2^(j-j/4)/(j+1)^3

/-- The scale `j` is large for the matching bound `K`. -/
def Large (K j : ℕ) : Prop := 16*K*(j/4)*(j+2)*(j+1)^3 ≤ 2^(j/4)

theorem tall_prime {n j q : ℕ} (hq : q∈tallSet n j) : q.Prime ∧ q≠2 ∧ q≤2^(j/4) := by
  obtain ⟨pre,odd,-⟩ := Finset.mem_filter.mp hq
  exact ⟨(Nat.mem_primesLE.mp pre).2,odd,(Nat.mem_primesLE.mp pre).1⟩

theorem tall_floor {n j q : ℕ} (hq : q∈tallSet n j) : floorExp j≤n.factorization q := by
  obtain ⟨pre,-,big⟩ := Finset.mem_filter.mp hq
  have le := (Nat.mem_primesLE.mp pre).1
  have split : 2^j=2^(j/4)*2^(j-j/4) := by
    rw [←pow_add]
    congr 1
    omega
  have lt : 2^(j/4)*2^(j-j/4) < 2^(j/4)*((j+1)^3*n.factorization q) := by
    rw [←split]
    apply big.trans_le
    calc
      q*n.factorization q*(j+1)^3 ≤ 2^(j/4)*n.factorization q*(j+1)^3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)
      _ = _ := by ring
  exact Nat.div_le_of_le_mul (Nat.lt_of_mul_lt_mul_left lt).le

theorem tallSet_card (n j : ℕ) : (tallSet n j).card≤2^(j/4) := by
  have sub : tallSet n j⊆Finset.Icc 1 (2^(j/4)) := by
    intro q hq
    obtain ⟨prime,-,le⟩ := tall_prime hq
    exact Finset.mem_Icc.mpr ⟨prime.one_le,le⟩
  simpa using Finset.card_le_card sub

theorem floor_large {K j : ℕ} (large : Large K j) :
    16*K*(j/4)*(j+2)*(2^(j/4)*2^(j/4)) ≤ floorExp j := by
  unfold floorExp
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have three : 2^(j/4)*(2^(j/4)*2^(j/4)) ≤ 2^(j-j/4) := by
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    16*K*(j/4)*(j+2)*(2^(j/4)*2^(j/4))*(j+1)^3
        = (16*K*(j/4)*(j+2)*(j+1)^3)*(2^(j/4)*2^(j/4)) := by ring
    _ ≤ 2^(j/4)*(2^(j/4)*2^(j/4)) := Nat.mul_le_mul_right _ large
    _ ≤ _ := three

/-- At a large scale with a tall prime, the least tall exponent exceeds the window. -/
theorem floor_window {K j : ℕ} (kp : 1≤K) (large : Large K j) (wp : 1≤j/4) :
    32*2^(j/4) ≤ floorExp j := by
  apply le_trans _ (floor_large large)
  have one : 1≤2^(j/4) := Nat.one_le_two_pow
  calc
    32*2^(j/4) = 16*1*1*2*(1*2^(j/4)) := by ring
    _ ≤ 16*K*(j/4)*(j+2)*(2^(j/4)*2^(j/4)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 kp) wp) (by omega))
        (Nat.mul_le_mul_right _ one)

/-- A tall prime at a large scale is a repeated odd source below its own exponent. -/
theorem tall_source {n j K q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (large : Large K j) (hq : q∈tallSet n j) :
    q∈repeatedSources n ∧ q≤n.factorization q ∧ 2≤n.factorization q ∧ 1≤j/4 := by
  obtain ⟨prime,odd,le⟩ := tall_prime hq
  have wp : 1≤j/4 := by
    rcases Nat.eq_zero_or_pos (j/4) with z | h
    · rw [z,pow_zero] at le
      have := prime.two_le
      omega
    · exact h
  have fw := floor_window kp large wp
  have fl := tall_floor hq
  have one : 1≤2^(j/4) := Nat.one_le_two_pow
  have dv : q∣n := Nat.dvd_of_factorization_pos (by omega)
  exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,dv,hn.2.ne'⟩,odd,by omega⟩,
    by omega,by omega,wp⟩

/-- The margin of `hubSize` for the full side `2^(j/4) - 1` at a large scale. -/
theorem tallMargin {K j u : ℕ} (kp : 1≤K) (large : Large K j) (wp : 1≤j/4) (uw : u≤2^(j/4))
    (e : ℕ) (he : floorExp j≤e) :
    8*(Nat.log 2 (2*e)+1)*K*((j/4)*((2^(j/4)-1)*u)) < e := by
  have fw := floor_window kp large wp
  have one : 1≤2^(j/4) := Nat.one_le_two_pow
  have θp : 0<floorExp j := by omega
  have logb : Nat.log 2 (2*floorExp j)+1≤j+2 := by
    have small : floorExp j≤2^j :=
      (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have lt : 2*floorExp j<2^(j+2) := by
      rw [pow_succ,pow_succ]
      omega
    have := Nat.log_lt_of_lt_pow (by omega) lt
    omega
  have side : (2^(j/4)-1)*u≤2^(j/4)*2^(j/4) := Nat.mul_le_mul (Nat.sub_le _ _) uw
  have hθ : 2*((8*K*((j/4)*((2^(j/4)-1)*u)))*(Nat.log 2 (2*floorExp j)+1))≤floorExp j := by
    apply le_trans _ (floor_large large)
    calc
      2*((8*K*((j/4)*((2^(j/4)-1)*u)))*(Nat.log 2 (2*floorExp j)+1))
          ≤ 2*((8*K*((j/4)*(2^(j/4)*2^(j/4))))*(j+2)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ side)) logb)
      _ = _ := by ring
  have key := logMargin hθ θp he
  calc
    8*(Nat.log 2 (2*e)+1)*K*((j/4)*((2^(j/4)-1)*u))
        = (8*K*((j/4)*((2^(j/4)-1)*u)))*(Nat.log 2 (2*e)+1) := by ring
    _ < e := key

/-- A source with exponent at least two has a full-order recipient among the primes of `n`. -/
theorem exists_edge {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (qn : q∈n.primeFactors)
    (odd : q≠2) (two : 2≤n.factorization q) : ∃r : ℕ,fullEdge n q r := by
  have prime := Nat.prime_of_mem_primeFactors qn
  have q3 : 3≤q := by have := prime.two_le; omega
  obtain ⟨r,rp,r2,dv,ord⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4.primitive_odd_shift q3 (prime.odd_of_ne_two odd) two
  have cap := oddCapacity hn rp r2
  have term : 1≤(q^n.factorization q+1).factorization r :=
    rp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
  have single : (q^n.factorization q+1).factorization r ≤
      ∑p∈n.primeFactors,(p^n.factorization p+1).factorization r :=
    Finset.single_le_sum (f:=fun p=>(p^n.factorization p+1).factorization r)
      (fun _ _=>Nat.zero_le _) qn
  have rn : r∣n := Nat.dvd_of_factorization_pos (by rw [←cap]; omega)
  exact ⟨r,Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩,r2,dv,ord⟩

/-- The exponent of a prime of `n` is at least the number of components that feed it. -/
theorem feeders_le {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (U : Finset ℕ)
    (sub : U⊆n.primeFactors) (edge : ∀q∈U,fullEdge n q r) : U.card≤n.factorization r := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨q₀,h₀⟩
  · simp
  have rp := Nat.prime_of_mem_primeFactors (edge q₀ h₀).1
  have r2 := (edge q₀ h₀).2.1
  have pos (q : ℕ) (hq : q∈U) : 1≤(q^n.factorization q+1).factorization r :=
    rp.factorization_pos_of_dvd (Nat.succ_ne_zero _) (edge q hq).2.2.1
  have s := Finset.sum_le_sum pos
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at s
  rw [←oddCapacity hn rp r2]
  exact s.trans (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _))

/-- **The hub of many tall primes.** Let `S` be a set of more than `T` tall primes at a large
scale `j`, with full-order matchings of size at most `K`. Then some prime `r` of `n` is the
full-order recipient of a set `U ⊆ S` with `T < K * (|U| + 1)`. Its exponent is at least
`|U|`. It exceeds `(2^(j/4))^(u+1)` for each `u` with `u * K < |U|`. -/
theorem hub_of_many {n j K T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (large : Large K j) (S : Finset ℕ) (sub : S⊆tallSet n j)
    (matching : ∀A⊆S,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) → (∀p∈A,fullEdge n p (f p)) → A.card≤K)
    (many : T<S.card) :
    ∃r : ℕ,∃U⊆S,T<K*(U.card+1) ∧ (∀q∈U,fullEdge n q r) ∧ U.card≤n.factorization r ∧
      ∀u : ℕ,u*K<U.card → (2^(j/4))^(u+1)≤r-1 := by
  classical
  obtain ⟨A₀,subA,E,aCap,eCap,cover⟩ := matchingCover matching
  let V := S\A₀
  have vs : V⊆S := Finset.sdiff_subset
  have source (q : ℕ) (hq : q∈S) := tall_source hn kp large (sub hq)
  have recip (q : ℕ) (hq : q∈V) : ∃r : ℕ,fullEdge n q r :=
    exists_edge hn (Finset.mem_filter.mp (source q (vs hq)).1).1 (tall_prime (sub (vs hq))).2.1
      (source q (vs hq)).2.2.1
  choose! rec hrec using recip
  have count := Finset.card_sdiff_add_card_eq_card subA
  rcases V.eq_empty_or_nonempty with empty | ⟨q₁,h₁⟩
  · refine ⟨0,∅,Finset.empty_subset _,?_,by simp,by simp,by simp⟩
    change (S\A₀)=∅ at empty
    rw [empty,Finset.card_empty] at count
    simp only [Finset.card_empty]
    omega
  have eNon : E.Nonempty := ⟨rec q₁,cover q₁ h₁ _ (hrec q₁ h₁)⟩
  obtain ⟨r,rE,top⟩ := E.exists_max_image (fun r=>(V.filter (fun q=>rec q=r)).card) eNon
  let U := V.filter (fun q=>rec q=r)
  have uv : U⊆V := Finset.filter_subset ..
  have maps : V.image rec⊆E := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    exact cover q hq _ (hrec q hq)
  have total := Finset.card_le_mul_card_image (f:=rec) V U.card (fun c hc=>top c (maps hc))
  have img : (V.image rec).card≤K := (Finset.card_le_card maps).trans eCap
  have vCard : V.card≤U.card*K := total.trans (Nat.mul_le_mul_left _ img)
  have edges (q : ℕ) (hq : q∈U) : fullEdge n q r := by
    have h := hrec q (uv hq)
    rwa [(Finset.mem_filter.mp hq).2] at h
  have inPrimes : U⊆n.primeFactors := fun q hq=>(Finset.mem_filter.mp (source q (vs (uv hq))).1).1
  refine ⟨r,U,uv.trans vs,?_,edges,feeders_le hn U inPrimes edges,?_⟩
  · change (S\A₀).card≤U.card*K at vCard
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm K]
    omega
  · intro u hu
    have wp := (source q₁ (vs h₁)).2.2.2
    have uw : u+1≤2^(j/4) := by
      have h₁ : u≤u*K := Nat.le_mul_of_pos_right u kp
      have h₂ := (Finset.card_le_card ((uv.trans vs).trans sub)).trans (tallSet_card n j)
      omega
    have size := hubSize (A:=2^(j/4)-1) (w:=j/4) (θ:=floorExp j) hn U E
      (fun q hq=>(source q (vs (uv hq))).1) eCap (fun q hq=>cover q (uv hq))
      (fun q hq=>(tall_prime (sub (vs (uv hq)))).2.2) (fun q hq=>tall_floor (sub (vs (uv hq))))
      edges hu (tallMargin kp large wp uw)
    rwa [Nat.sub_add_cancel Nat.one_le_two_pow] at size

/-- **The hub at a saturated scale.** The count `T` is limited by the window inequality of
`FableSieveTail1052.unsaturated_of_fewTall` only. -/
theorem saturatedHub {n j K T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (large : Large K j)
    (matching : ∀A⊆tallSet n j,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
      (∀p∈A,fullEdge n p (f p)) → A.card≤K)
    (tp : 1≤T)
    (big : Real.exp 4*(T:ℝ)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log (((2^(j/4) : ℕ):ℝ)+1))
    (sat : Saturated n j) :
    ∃r : ℕ,∃U⊆tallSet n j,T<K*(U.card+1) ∧ (∀q∈U,fullEdge n q r) ∧ U.card≤n.factorization r ∧
      ∀u : ℕ,u*K<U.card → (2^(j/4))^(u+1)≤r-1 := by
  apply hub_of_many hn kp large (tallSet n j) (Finset.Subset.refl _) matching
  by_contra! few
  have size : (2^(j/4))^4≤2^j := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact unsaturated_of_fewTall tp size few big sat

/-- The primes of the window that divide `p+1` for many simple primes `p` of block `j`. -/
def tallHitSet (n j : ℕ) : Finset ℕ :=
  (Nat.primesLE (2^(j/4))).filter (fun q=>q≠2 ∧ 2^j<q*blockHits n j q*(j+1)^3)

/-- The exact incoming valuation turns a hit-tall prime into a tall prime. -/
theorem tallHit_subset {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (j : ℕ) :
    tallHitSet n j⊆tallSet n j := by
  intro q hq
  obtain ⟨pre,odd,big⟩ := Finset.mem_filter.mp hq
  have prime := (Nat.mem_primesLE.mp pre).2
  refine Finset.mem_filter.mpr ⟨pre,odd,big.trans_le ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (blockHits_le hn j prime odd))

/-- A scale with at most `T` hit-tall primes in a window is not hit-saturated. -/
theorem hitUnsaturated_of_fewTall {n j y T : ℕ} (tp : 1≤T) (size : y^4≤2^j)
    (few : ((Nat.primesLE y).filter (fun q=>q≠2 ∧ 2^j<q*blockHits n j q*(j+1)^3)).card≤T)
    (big : Real.exp 4*(T:ℝ)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log ((y:ℝ)+1)) : ¬HitSaturated n j := by
  classical
  let E := (Nat.primesLE y).filter (fun q=>q≠2 ∧ 2^j<q*blockHits n j q*(j+1)^3)
  have tr : (0:ℝ)<T := by exact_mod_cast tp
  have eh : (∑q∈E,(q:ℝ)⁻¹) ≤ 2+Real.log T :=
    harmonicCount E tp (fun q hq=>(Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2.one_le) few
  have expo : Real.exp (2+(2+Real.log T)) = Real.exp 4*T := by
    rw [show (2:ℝ)+(2+Real.log T)=4+Real.log T by ring,Real.exp_add,Real.exp_log tr]
  apply hitUnsaturated_of_window E eh size ?_ (by rw [expo]; exact big)
  intro q prime odd le out
  by_contra h
  exact out (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le,prime⟩,odd,not_le.mp h⟩)

/-- **The hub at a hit-saturated scale.** Each feeder `q` of the hub divides `p+1` for more
than `2^j / (q (j+1)^3)` simple primes `p` of block `j`. -/
theorem hitSaturatedHub {n j K T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (large : Large K j)
    (matching : ∀A⊆tallSet n j,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
      (∀p∈A,fullEdge n p (f p)) → A.card≤K)
    (tp : 1≤T)
    (big : Real.exp 4*(T:ℝ)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log (((2^(j/4) : ℕ):ℝ)+1))
    (sat : HitSaturated n j) :
    ∃r : ℕ,∃U⊆tallHitSet n j,T<K*(U.card+1) ∧ (∀q∈U,fullEdge n q r) ∧
      U.card≤n.factorization r ∧ ∀u : ℕ,u*K<U.card → (2^(j/4))^(u+1)≤r-1 := by
  apply hub_of_many hn kp large (tallHitSet n j) (tallHit_subset hn j)
    (fun A sub=>matching A (sub.trans (tallHit_subset hn j)))
  by_contra! few
  have size : (2^(j/4))^4≤2^j := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact hitUnsaturated_of_fewTall tp size few big sat

#print axioms hubRoom
#print axioms hubSize
#print axioms hub_of_many
#print axioms saturatedHub
#print axioms hitSaturatedHub
end FableSaturatedSupply1052
