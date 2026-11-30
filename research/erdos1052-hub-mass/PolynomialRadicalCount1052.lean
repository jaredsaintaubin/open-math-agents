import PrimitiveRadicalWindow1052
import SmoothPrimitiveRank1052

/-! Evertse's binary-form estimate has polynomial dependence on the degree
for a fixed number of allowed primes. This is its quantitative cyclotomic
specialization and the ensuing bound for each finite radical cutoff. -/
namespace PrimitiveSmooth1052
open Polynomial

def polynomialCyclotomicCount : Prop :=
  ∀s : ℕ,∃A b : ℕ,∀j : ℕ,3≤j → ∀T W : Finset ℕ,T.card ≤ s →
    (∀x∈W,2≤x ∧ (eval (x:ℤ) (cyclotomic j ℤ)).natAbs.primeFactors⊆T) →
    W.card≤A*(j+1)^b

theorem countRadicalCutoff (poly : polynomialCyclotomicCount) (s : ℕ) :
    ∃C b : ℕ,∀{n : ℕ},Erdos1052.IsUnitaryPerfect n → ∀E P : Finset ℕ,
      E.card ≤ s → P⊆repeatedSources n → (∀p∈P,∀r,fullEdge n p r → r∈E) →
      ∀Y : ℕ,(∀p∈P,radicalHeight (2*n.factorization p)≤Y) → P.card≤C*(Y+1)^b := by
  classical
  obtain ⟨C,b,dioph⟩:=poly (s+1)
  refine ⟨C,b+2,?_⟩
  intro n hn E P se ps cover Y yy
  have find (p : ℕ) (hp:p∈P) : ∃k j l : ℕ,0<k ∧ 3≤j ∧ j≤Y ∧ l≤Y ∧
      (eval ((p^k:ℕ):ℤ) (cyclotomic j ℤ)).natAbs.primeFactors⊆insert l E := by
    obtain ⟨pm,_,ep⟩:=Finset.mem_filter.mp (ps hp)
    have pos:=(Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    have two : 2≤n.factorization p := by omega
    obtain ⟨j,k,j0,jmax,k0,eq⟩:=radicalCompression (2*n.factorization p) (by omega)
    obtain ⟨l,lmax,parts⟩:=oneExceptional hn pm two E (fun r rn r2 dv ord=>cover p hp r ⟨rn,r2,dv,ord⟩)
    refine ⟨k,j,l,k0,j0,jmax.trans (yy p hp),lmax.trans (yy p hp),?_⟩
    simpa only [Nat.cast_pow,←eq (p:ℤ)] using parts
  choose! k j l cond using find
  let key (p : ℕ):=(j p,l p)
  let z (p : ℕ):=p^(k p)
  let box := (Finset.range (Y+1)) ×ˢ (Finset.range (Y+1))
  have maps (p : ℕ) (hp:p∈P) : key p∈box := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (show j p<Y+1 from Nat.lt_succ_of_le (cond p hp).2.2.1),Finset.mem_range.mpr (show l p<Y+1 from Nat.lt_succ_of_le (cond p hp).2.2.2.1)⟩
  have prime (p : ℕ) (hp:p∈P) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (ps hp)).1
  have bound (v : ℕ×ℕ) (hv:v∈box) :
      (P.filter (fun p=>key p=v)).card≤C*(Y+1)^b := by
    let F:=P.filter (fun p=>key p=v)
    by_cases fne : F.Nonempty
    · obtain ⟨p₀,h₀⟩:=fne
      obtain ⟨p₀m,first⟩:=Finset.mem_filter.mp h₀
      have ej : j p₀=v.1 := congrArg Prod.fst first
      have jp : 3≤v.1 := ej ▸ (cond p₀ p₀m).2.1
      have siz : (insert v.2 E).card≤ s+1 := (Finset.card_insert_le ..).trans (Nat.add_le_add_right se 1)
      have inj : Set.InjOn z (F:Set ℕ) := by
        intro p hp r hr eq
        have pp:=(Finset.mem_filter.mp hp).1
        have rp:=(Finset.mem_filter.mp hr).1
        have dv : p∣z r := by rw [←eq]; exact dvd_pow_self p (cond p pp).1.ne'
        exact (Nat.prime_dvd_prime_iff_eq (prime p pp) (prime r rp)).mp ((prime p pp).dvd_of_dvd_pow dv)
      have num:=dioph v.1 jp (insert v.2 E) (F.image z) siz (fun x hx=>by
        obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp hx
        obtain ⟨hp,eq⟩:=Finset.mem_filter.mp pm
        have a : j p=v.1 := congrArg Prod.fst eq
        have b' : l p=v.2 := congrArg Prod.snd eq
        exact ⟨Nat.one_lt_pow (cond p hp).1.ne' (prime p hp).one_lt,by simpa only [z,a,b'] using (cond p hp).2.2.2.2⟩)
      rw [Finset.card_image_of_injOn inj] at num
      have jl:=Finset.mem_range.mp (Finset.mem_product.mp hv).1
      exact num.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : v.1+1≤Y+1) b))
    · change F.card≤C*(Y+1)^b
      rw [Finset.not_nonempty_iff_eq_empty.mp fne,Finset.card_empty]
      exact Nat.zero_le _
  have sum:=Finset.sum_le_sum bound
  have eq:=Finset.sum_fiberwise_of_maps_to (g:=key) (s:=P) (t:=box) maps (fun _=>1:ℕ→ℕ)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at eq sum
  rw [eq] at sum
  have cb : box.card=(Y+1)*(Y+1) := by simp [box]
  rw [cb] at sum
  calc P.card ≤ (Y+1)*(Y+1)*(C*(Y+1)^b) := sum
       _ = C*(Y+1)^(b+2) := by rw [pow_add]; ring

#print axioms countRadicalCutoff
end PrimitiveSmooth1052