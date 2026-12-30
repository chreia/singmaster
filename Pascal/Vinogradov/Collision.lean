module

public import Pascal.Vinogradov.Sums

/-!
# The contribution from repeated residues

A marked collision frees one residue digit. Replacing this digit by
an arbitrary residue injects the enlarged set into a box of twice the side.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Vinogradov

open Finset
open scoped Classical

variable {p k s N : ℕ}

def distinct (p : ℕ) (x : Fin k → ℕ) : Prop :=
  Function.Injective (fun i => x i % p)

def good (k N p : ℕ) := (tuples k N).filter (distinct p)

def bad (k N p : ℕ) := (tuples k N).filter (fun x => ¬ distinct p x)

def collide (N p : ℕ) (i j : Fin k) :=
  (tuples k N).filter fun x => i ≠ j ∧ x i % p = x j % p

theorem inject_digit (hp : 0 < p) {a b q r : ℕ} (ha : a < p) (hb : b < p)
    (he : a + p*q = b + p*r) : a=b ∧ q=r := by
  have h := congrArg (fun u => u%p) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  subst b
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel he)⟩

theorem collide_count (hp : 0 < p) (hp' : p ≤ N) (i j : Fin k) :
    (collide N p i j).card * p ≤ (2*N)^k := by
  let replace (u : (Fin k → ℕ) × ℕ) (a : Fin k) :=
    if a=i then u.2 + p*(u.1 i / p) else u.1 a
  have h : (collide N p i j ×ˢ range p).card ≤ (tuples k (2*N)).card := by
    apply card_le_card_of_injOn replace
    · rintro ⟨x,v⟩ hu
      obtain ⟨hx,hv⟩ := mem_product.mp hu
      have hh : ∀ a, x a < N := mem_tuples.mp (mem_filter.mp hx).1
      refine mem_tuples.mpr fun a => ?_
      dsimp [replace]
      split
      · have hl := Nat.add_lt_add (mem_range.mp hv) ((Nat.mul_div_le (x i) p).trans_lt (hh i))
        omega
      have := hh a
      omega
    rintro ⟨x,v⟩ hx ⟨y,w⟩ hy he
    obtain ⟨hx,hv⟩ := mem_product.mp hx
    obtain ⟨hy,hw⟩ := mem_product.mp hy
    obtain ⟨hij,hx'⟩ := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2.2
    have hh (b : Fin k) (hb : b ≠ i) : x b = y b := by
      simpa only [replace,ite_eq_right hb] using congrFun he b
    have h₁ : v + p*(x i / p) = w + p*(y i / p) := by
      simpa only [replace,ite_eq_left rfl] using congrFun he i
    obtain ⟨hvw,hq⟩ := inject_digit hp (mem_range.mp hv) (mem_range.mp hw) h₁
    refine Prod.ext (funext fun b => ?_) hvw
    by_cases hb : b=i
    · subst b
      calc
        x i = x i % p + p*(x i / p) := (Nat.mod_add_div _ _).symm
        _ = y i % p + p*(y i / p) := by
          change x i%p = x j%p at hx'
          change y i%p = y j%p at hy'
          rw [hx',hy',hh j (Ne.symm hij),hq]
        _ = y i := Nat.mod_add_div _ _
    exact hh b hb
  simpa only [card_product, card_range, card_tuples] using h


theorem bad_count (hp : 0 < p) (hp' : p ≤ N) :
    (bad k N p).card * p ≤ k*k*(2*N)^k := by
  let T := univ (α := Fin k × Fin k)
  let C (a : Fin k × Fin k) := collide N p a.1 a.2
  have h : bad k N p ⊆ T.biUnion C := by
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    unfold distinct Function.Injective at hd
    push Not at hd
    obtain ⟨i,j,he,hn⟩ := hd
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨hx,hn,he⟩⟩
  apply (Nat.mul_le_mul_right p ((card_le_card h).trans card_biUnion_le)).trans
  rw [sum_mul]
  apply (sum_le_sum (s := T) (g := fun _ => (2*N)^k) (fun a _ =>
    collide_count hp hp' a.1 a.2)).trans
  simp [T]

theorem split_sum (L : ℕ) (a : Fin k → ℕ) (N p : ℕ) :
    trig L a (range N)^k = blockSum L a (good k N p) + blockSum L a (bad k N p) := by
  rw [trig_pow]
  exact (sum_filter_add_sum_filter_not (tuples k N) (distinct p) _).symm

theorem block_bad {L : ℕ} (a : Fin k → ℕ) (hp : 0 < p) (hp' : p ≤ N) :
    ‖blockSum L a (bad k N p)‖ ≤ (k:ℝ)*k*(2*N)^k/p := by
  have hb : ‖blockSum L a (bad k N p)‖ ≤ ((bad k N p).card : ℝ) := by
    apply (norm_sum_le _ _).trans_eq
    simp [norm_charVec]
  apply hb.trans
  rw [le_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < p)]
  exact_mod_cast bad_count (k := k) hp hp'

end Singmaster.Vinogradov
