module

public import Pascal.Vinogradov.Residue

/-!
# Translation and division of moment equations

A common translation preserves equality of all power sums through degree
k. Taking the translation p minus the residue makes every entry outside
the two selected blocks a multiple of p.
-/

@[expose] public section

namespace Singmaster.Vinogradov

open Finset

variable {k n s p N ξ : ℕ}
variable {x y : Fin n → ℕ} {u v : Fin s → ℕ}

def translateTuple (c : ℕ) (x : Fin s → ℕ) (i : Fin s) := x i + c

private theorem translate_sum (x : Fin s → ℕ) (c j : ℕ) :
    ∑ i, (x i + c)^j =
      ∑ l ∈ range (j+1), (∑ i, x i ^ l) * c^(j-l) * (j.choose l : ℕ) := by
  simp_rw [add_pow]
  rw [sum_comm]
  simp only [sum_mul, Nat.cast_id]

theorem translate_moments (c : ℕ) (h : moment k x + moment k u = moment k y + moment k v) :
    moment k (translateTuple c x) + moment k (translateTuple c u) =
      moment k (translateTuple c y) + moment k (translateTuple c v) := by
  funext j
  simp only [Pi.add_apply, moment, translateTuple, translate_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  have he : ∑ i, x i ^ l + ∑ i, u i ^ l = ∑ i, y i ^ l + ∑ i, v i ^ l := by
    cases l with
    | zero => simp
    | succ l =>
      have hlt := mem_range.mp hl
      exact congrFun h ⟨l, by omega⟩
  rw [← add_mul, ← add_mul, he, add_mul, add_mul]

def quotientTuple (p : ℕ) (u : Fin s → ℕ) (i : Fin s) := u i / p + 1

theorem quotient_mem (hu : u ∈ cube s (residue N p ξ)) :
    quotientTuple p u ∈ tuples s (N/p+2) := by
  apply mem_tuples.mpr
  intro i
  have h := mem_range.mp (mem_filter.mp (mem_cube.mp hu i)).1
  exact Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.div_le_div_right h.le))

theorem quotient_injective (hu : u ∈ cube s (residue N p ξ))
    (hv : v ∈ cube s (residue N p ξ))
    (h : quotientTuple p u = quotientTuple p v) : u = v := by
  funext i
  have hq : u i / p = v i / p := Nat.add_right_cancel (congrFun h i)
  have hr := (mem_filter.mp (mem_cube.mp hu i)).2.trans (mem_filter.mp (mem_cube.mp hv i)).2.symm
  exact (Nat.mod_add_div (u i) p).symm.trans
    ((congrArg₂ (· + ·) hr (congrArg (p * ·) hq)).trans (Nat.mod_add_div (v i) p))

theorem quotient_moment (hξ : ξ < p) (hu : u ∈ cube s (residue N p ξ)) (j : Fin k) :
    moment k (translateTuple (p-ξ) u) j =
      p^(j.val+1) * moment k (quotientTuple p u) j := by
  rw [moment, moment, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_pow]
  apply congrArg (· ^ (j.val+1))
  have h := Nat.mod_add_div (u i) p
  rw [(mem_filter.mp (mem_cube.mp hu i)).2] at h
  rw [translateTuple, quotientTuple, mul_add, mul_one]
  omega

theorem selected_congruent (hξ : ξ < p)
    (hu : u ∈ cube s (residue N p ξ)) (hv : v ∈ cube s (residue N p ξ))
    (h : moment k x + moment k u = moment k y + moment k v) (j : Fin k) :
    (∑ i, (x i+(p-ξ))^(j.val+1)) ≡
      (∑ i, (y i+(p-ξ))^(j.val+1)) [MOD p^(j.val+1)] := by
  have he := congrFun (translate_moments (p-ξ) h) j
  rw [Pi.add_apply, Pi.add_apply, quotient_moment hξ hu, quotient_moment hξ hv] at he
  have hm := congrArg (· % p^(j.val+1)) he
  simp only [Nat.add_mul_mod_self_left] at hm
  exact hm

theorem quotient_eq (hξ : ξ < p)
    (hu : u ∈ cube s (residue N p ξ)) (hv : v ∈ cube s (residue N p ξ))
    (h : moment k u = moment k v) :
    moment k (quotientTuple p u) = moment k (quotientTuple p v) := by
  have he := translate_moments (p-ξ) (congrArg (moment k u + ·) h)
  have ht := add_left_cancel he
  funext j
  have hh := congrFun ht j
  rw [quotient_moment hξ hu, quotient_moment hξ hv] at hh
  exact Nat.mul_left_cancel (Nat.pow_pos (by omega)) hh

theorem residual_le (k s : ℕ) (N : ℕ) (hξ : ξ < p) :
    energy (cube s (residue N p ξ)) (moment k) ≤ J k s (N/p + 2) := by
  unfold energy J
  apply card_le_card_of_injOn (fun z => (quotientTuple p z.1, quotientTuple p z.2))
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨quotient_mem hu, quotient_mem hv⟩,
      quotient_eq hξ hu hv he⟩
  · intro z hz w hw he
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨hu',hv'⟩ := mem_product.mp (mem_filter.mp hw).1
    exact Prod.ext (quotient_injective hu hu' (congrArg Prod.fst he))
      (quotient_injective hv hv' (congrArg Prod.snd he))

end Singmaster.Vinogradov
