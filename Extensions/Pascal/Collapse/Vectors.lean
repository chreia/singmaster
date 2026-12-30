module

public import Pascal.Collapse.API
public import Pascal.Collapse.Count

/-!
# Columns for the auxiliary determinant

After specializing the first row at a root, large powers of one
indeterminate separate the remaining three variables. The resulting
degree, together with the first row power and the small first exponent,
recovers all seven exponents of a column.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Graph Slot MvPolynomial

variable {p h : ℕ}

@[ext] structure Label (p h : ℕ) where
  k : ℕ
  a : ℕ
  b : ℕ
  i : ℕ
  j : ℕ
  u : ℕ
  v : ℕ
  hi : i < h
  hj : j < h
  family :
    (k = 200 ∧ a+b < 200*p ∧ u < 3000 ∧ v < 3000) ∨
    (k = 0 ∧ 400*p ≤ a+b ∧ a+b < 600*p ∧ u < 3200 ∧ v < 3200)

def label : Vectors p h → Label p h
  | ((i,j), .inl (t,u,v)) =>
    ⟨200,first t,Contact.second t,i,j,u,v,i.isLt,j.isLt,
      Or.inl ⟨rfl,triangular t,u.isLt,v.isLt⟩⟩
  | ((i,j), .inr (t,u,v)) =>
    ⟨0,(bandIndex t).1,(bandIndex t).2,i,j,u,v,i.isLt,j.isLt,
      Or.inr ⟨rfl,(band_range t).1,(band_range t).2,u.isLt,v.isLt⟩⟩

theorem label_injective : Function.Injective (label (p := p) (h := h)) := by
  rintro ⟨⟨i,j⟩,⟨t,u,v⟩|⟨t,u,v⟩⟩ ⟨⟨i',j'⟩,⟨t',u',v'⟩|⟨t',u',v'⟩⟩ e <;>
    simp only [label,Label.mk.injEq] at e
  · exact Prod.ext (Prod.ext (Fin.ext e.2.2.2.1) (Fin.ext e.2.2.2.2.1))
      (congrArg Sum.inl (Prod.ext (tri_ext e.2.1 e.2.2.1)
        (Prod.ext (Fin.ext e.2.2.2.2.2.1) (Fin.ext e.2.2.2.2.2.2))))
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · exact Prod.ext (Prod.ext (Fin.ext e.2.2.2.1) (Fin.ext e.2.2.2.2.1))
      (congrArg Sum.inr (Prod.ext (band_injective (Prod.ext e.2.1 e.2.2.1))
        (Prod.ext (Fin.ext e.2.2.2.2.2.1) (Fin.ext e.2.2.2.2.2.2))))

/-- Spacing between successive upper exponents in the one-variable test. -/
def gap (p h : ℕ) := 600*p*h

namespace Label

theorem limits (s : Label p h) :
    s.k ≤ 200 ∧ 400*p ≤ s.a+s.b+2*p*s.k ∧ s.a+s.b+2*p*s.k < 600*p ∧
    s.k+s.u < 3200 ∧ s.k+s.v < 3200 := by
  rcases s.family with ⟨hk,_⟩ | ⟨hk,_⟩ <;> rw [hk] <;> omega

def level (s : Label p h) := s.b + p*s.k

def frequency (s : Label p h) :=
  gap p h * (3200*s.v+(s.k+s.u)) + (h*s.level+s.j)

theorem level_lt (s : Label p h) : s.level < 600*p := by
  unfold level
  rcases s.family with ⟨hk,_⟩ | ⟨hk,_⟩ <;> rw [hk] <;> omega

theorem small_lt (s : Label p h) : h*s.level+s.j < gap p h := by
  calc
    h*s.level+s.j < h*s.level+h := Nat.add_lt_add_left s.hj _
    _ = h*(s.level+1) := (Nat.mul_succ ..).symm
    _ ≤ h*(600*p) := Nat.mul_le_mul_left h s.level_lt
    _ = gap p h := Nat.mul_comm _ _

private theorem digits {m a b i j : ℕ} (hi : i < m) (hj : j < m)
    (e : m*a+i = m*b+j) : a = b ∧ i = j := by
  have hm : 0 < m := by omega
  have hq := congrArg (fun t => t / m) e
  have hr := congrArg (fun t => t % m) e
  simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, Nat.add_zero] at hq
  simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hr
  exact ⟨hq,hr⟩

theorem key {s t : Label p h} (ha : s.a = t.a) (hf : s.frequency = t.frequency) :
    s.k = t.k ∧ (s.i = t.i → s = t) := by
  obtain ⟨hu,hl⟩ := digits s.small_lt t.small_lt hf
  obtain ⟨hv,hku⟩ := digits s.limits.2.2.2.1 t.limits.2.2.2.1 hu
  obtain ⟨hlev,hj⟩ := digits s.hj t.hj hl
  unfold level at hlev
  have hk : s.k = t.k := by
    rcases s.family with ⟨hs,_⟩ | ⟨hs,_⟩ <;> rcases t.family with ⟨ht,_⟩ | ⟨ht,_⟩ <;>
      rw [hs, ht] at hlev <;> omega
  rw [hk] at hlev
  exact ⟨hk, fun hi => Label.ext hk ha (by omega) hi hj (by omega) hv⟩

end Label

variable {K : Type*} [CommRing K]

/-- The part of a column that remains after division by the first row power. -/
noncomputable def tail (L N : W p (Poly K)) (s : Label p h) (v : K) : Poly K :=
  C v * det L N ^ s.k * N.lo ^ s.b * X x ^ s.i * X y ^ s.j * X z ^ s.u * X w ^ s.v

noncomputable def assemble (h : ℕ) (L N : W p (Poly K)) :
    (Vectors p h → K) →+ Poly K :=
  AddMonoidHom.mk' (fun a => ∑ i, L.lo ^ (label i).a * tail L N (label i) (a i)) (by
    intro a b
    simp only [Pi.add_apply, tail, map_add, add_mul, mul_add, Finset.sum_add_distrib])

theorem assemble_apply (L N : W p (Poly K)) (a : Vectors p h → K) :
    assemble h L N a = ∑ i, L.lo ^ (label i).a * tail L N (label i) (a i) := rfl

theorem tail_zero (L N : W p (Poly K)) (s : Label p h) : tail L N s 0 = 0 := by
  simp [tail]

private theorem sum_built {ι : Type*} {L N : W p (Poly K)} (S : Finset ι)
    (f : ι → Poly K) (hf : ∀ i, Built h L N (f i)) : Built h L N (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert a S ha ih => rw [Finset.sum_insert ha]; exact .add (hf a) ih

theorem assemble_built (L N : W p (Poly K)) (a : Vectors p h → K) :
    Built h L N (assemble h L N a) := by
  rw [assemble_apply]
  apply sum_built
  intro i
  let s := label i
  obtain ⟨hk,hmin,hmax,hu,hv⟩ := s.limits
  have ht := Built.term (h := h) (L := L) (N := N) (a i) s.k s.a s.b s.i s.j s.u s.v hk
    (by omega) hmin s.hi s.hj (by omega) (by omega)
  convert ht using 1
  unfold tail
  dsimp only [s]
  ac_rfl

end Singmaster.Collapse
