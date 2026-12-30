module

public import Pascal.Grid.Transfer

/-!
# Separation by shifts in the first direction

If an irreducible polynomial vanishes at a mark and at a target, both
its partial degrees are positive. Its translates in the first direction
are pairwise coprime. More than Bk of them would exceed the second degree.
-/

@[expose] public section

namespace Singmaster.FixedWide

open Singmaster.Grid
open Singmaster.Affine (Poly separated misses)
open Finset MvPolynomial

variable {K : Type*} [Field K] {p B m k n N : ℕ}

theorem degree_second_pos {x y a b : K} {q : Poly K}
    (hq : Irreducible q) (hz : atPoint x y q = 0)
    (ht : atPoint a b q = 0) (hx : a ≠ x) : 0 < q.degreeOf 1 := by
  by_contra! h
  have hl : onLine x y 0 1 q = 0 := by
    conv_rhs => rw [← map_zero Polynomial.C, ← hz]
    change onLine x y 0 1 q = (Polynomial.C.comp (atPoint x y)) q
    apply hom_congr_vars _ _ rfl
    · ext c
      simp
    · intro i hi _
      have hi' : i ≠ 1 := by
        rintro rfl
        exact mem_vars_iff_degreeOf_ne_zero.mp hi (Nat.eq_zero_of_le_zero h)
      rw [show i = 0 by omega]
      simp
  have hv := zero_parallel hq hl ht
  rw [one_mul, zero_mul] at hv
  exact hx (sub_eq_zero.mp hv)

private theorem factor_count_second {ι : Type*} {S : Finset ι} {f : Poly K}
    (hf : f ≠ 0) (q : ι → Poly K) (hirr : ∀ i ∈ S, Irreducible (q i))
    (hd : ∀ i ∈ S, q i ∣ f) (hpos : ∀ i ∈ S, 0 < (q i).degreeOf 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, q i ∣ q j → i = j) :
    S.card ≤ f.degreeOf 1 := by
  classical
  have hdiv : (∏ i ∈ S, q i) ∣ f := by
    apply Finset.prod_dvd_of_isRelPrime _ hd
    intro i hi j hj hne
    exact (hirr i hi).isRelPrime_iff_not_dvd.mpr (fun h => hne (hsep i hi j hj h))
  have hdeg := Grid.degreeOf_le_of_dvd hf hdiv 1
  rw [degreeOf_prod_eq _ _ (fun i hi => (hirr i hi).ne_zero)] at hdeg
  simpa only [sum_const, smul_eq_mul, Nat.mul_one] using
    (Finset.sum_le_sum (f := fun _ => 1) (g := fun i => (q i).degreeOf 1)
      (s := S) hpos).trans hdeg

abbrev Slide (B k : ℕ) := Fin (B*k+1)

def offset (s : Slide B k) : ℕ × ℕ := (s.val, 0)

variable [CharP K p] {τ : Type*} {T : Finset τ} {φ : τ → K × K}

theorem separated_slides {f : Poly K}
    (hf : f ≠ 0) (hf₁ : f.degreeOf 0 ≤ B*m) (hf₂ : f.degreeOf 1 ≤ B*k)
    (hB : 0 < B) (hp : lineThreshold B m k n N < p)
    (hn : m ≤ n) (hN : k ≤ N) (hw : inWindow m k n N T φ) :
    separated m k T φ (fun i : Slide B k => translate (offset i) f) := by
  intro q hq hd hmiss t ht
  unfold misses at hmiss
  push Not at hmiss
  obtain ⟨i,hi,j,hj,hz⟩ := hmiss
  obtain ⟨a,b,ha,hb,he⟩ := hw t ht
  rw [he]
  intro ht'
  have htop := (max_lt_iff.mp hp).2
  have hp₁ : n+m < p :=
    (Nat.le_mul_of_pos_left _ (show 0 < 50*B by omega)).trans_lt
      ((Nat.le_add_right _ _).trans_lt htop)
  have hp₂ : N+k < p :=
    (Nat.le_mul_of_pos_left _ (show 0 < 50*B by omega)).trans_lt
      ((Nat.le_add_left _ _).trans_lt htop)
  have hx : ((n+a : ℕ) : K) ≠ (i : K) := by
    intro he
    have eq := small_cast_injective (by omega) (by omega) hp₁ he
    omega
  have hy : ((N+b : ℕ) : K) ≠ (j : K) := by
    intro he
    have eq := small_cast_injective (by omega) (by omega) hp₂ he
    omega
  have hd₀ : q ∣ f := by
    simpa only [offset, translate_zero] using hd (⟨0,Nat.succ_pos _⟩ : Slide B k)
  have hdeg' : B*m + B*k < p := by
    apply lt_of_le_of_lt _ htop
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega))
      (Nat.mul_le_mul (by omega) (by omega))
  have hdeg : q.degreeOf 0 + q.degreeOf 1 < p := by
    exact (Nat.add_le_add ((Grid.degreeOf_le_of_dvd hf hd₀ 0).trans hf₁)
      ((Grid.degreeOf_le_of_dvd hf hd₀ 1).trans hf₂)).trans_lt hdeg'
  let F (s : Slide B k) := shift (s.val : K) 0 q
  have hc : (univ : Finset (Slide B k)).card ≤ f.degreeOf 1 := by
    apply factor_count_second hf F
    · exact fun _ _ => irreducible_shift hq _ _
    · intro s _
      simpa only [offset, F, Nat.cast_zero] using shift_dvd_of_dvd_translate (hd s)
    · intro s _
      rw [show F s = shift (s.val : K) 0 q by rfl, degreeOf_shift]
      exact degree_second_pos hq hz ht' hx
    · intro s _ s' _ hs
      have heq := same_constant_of_dvd hq hdeg hz ht' hs
      simp only [mul_zero, add_zero] at heq
      have hh := mul_left_cancel₀ (sub_ne_zero.mpr hy) heq
      exact Fin.ext (small_cast_injective (M := B*k) (by omega) (by omega) (by omega) hh)
  rw [card_univ, Fintype.card_fin] at hc
  omega

end Singmaster.FixedWide
