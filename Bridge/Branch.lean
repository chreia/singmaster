module

public import Bridge.Touch

/-!
# The position selector

For a fixed branch, one tested position suffices. Reindexing the slots
and changing the middle label creates every other position. This choice
needs to be transmitted only to the sites of the original word.
-/

@[expose] public section
open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic

variable {V R B : Type} {X : V → Type} {m : ℕ} [DecidableEq V] [CommRing R]

def Reads (S : Finset V) (T : Arr X R) : Prop :=
  ∀ x y, (∀ v ∈ S, x v = y v) → T x = T y

def hold (S : Finset V) (d : ∀ v, X v) (v : V) (z : Out X m B v) : Out X m B v :=
  if v ∈ S then z else ((fun _ => d v,z.1.2),z.2)

def focus (S : Finset V) (d : ∀ v, X v) (F : Arr (Out X m B) R) : Arr (Out X m B) R :=
  fun z => F (fun v => hold S d v (z v))

omit [DecidableEq V] in
theorem Reads.reduce {S : Finset V} {T : Arr X ℤ} (h : Reads S T) (p : ℕ) :
    Reads S (Arithmetic.reduce p T) := by
  intro x y he
  simp only [Arithmetic.reduce,h x y he]

theorem focus_ideal {C U : Arr X R} {S : Finset V} (d : ∀ v, X v)
    (hc : Reads S C) (hu : Reads S U)
    (J : Finset V) (m : ℕ) (G : Arr (fun _ : V => B) R) :
    focus S d (pair (ideal m J C U) G) = pair (ideal m J C U) G := by
  funext z
  unfold focus pair ideal blocks
  have h₁ (v : V) : (hold S d v (z v)).1.2 = (z v).1.2 := by simp [hold]; split <;> rfl
  have h₂ (v : V) : (hold S d v (z v)).2 = (z v).2 := by simp [hold]; split <;> rfl
  simp only [h₁,h₂]
  congr 1
  apply sum_congr rfl
  intro i _
  split
  · apply prod_congr rfl
    intro j _
    by_cases h : j = i
    · rw [ite_eq_left h]
      apply hc
      intro v hv
      simp [hold,hv]
    · rw [ite_eq_right h]
      apply hu
      intro v hv
      simp [hold,hv]
  · rfl

def position (u : V) (o i : Fin m) (v : V) (z : Out X m B v) :
    PacketAt X B v × Tagged m X v :=
  (item i v z, z.1.1 ∘ Equiv.swap o i,
   if v = u then (Equiv.swap o i).symm z.1.2 else z.1.2)

def keep (a t : V) (i : Fin m) (v : V) (z : Out X m B v) : R :=
  if (v = a ∨ v = t) → z.1.2 = i then 1 else 0

variable [Fintype V] {a t u : V} {S : Finset V}

theorem keep_prod (a t : V) (i : Fin m) (z : ∀ v, Out X m B v) :
    (∏ v, keep a t i v (z v) : R) = if (z a).1.2 = i ∧ (z t).1.2 = i then 1 else 0 := by
  split
  · rename_i h
    apply prod_eq_one
    intro v _
    refine ite_eq_left ?_
    rintro (rfl | rfl)
    · exact h.1
    · exact h.2
  · rename_i h
    by_cases ha : (z a).1.2 = i
    · exact prod_eq_zero (mem_univ t) (ite_eq_right fun ht => h ⟨ha,ht (Or.inr rfl)⟩)
    · exact prod_eq_zero (mem_univ a) (ite_eq_right fun hh => ha (hh (Or.inl rfl)))

theorem put_position (a t u : V) (o i : Fin m) (C U : Arr X R) (b : Bool)
    (F : Arr (PacketAt X B) R) :
    put a t i F (rest u C U i b) =
       pull (position u o i) (keep a t i) (pair F (rest u C U o b)) := by
  funext z
  have he := rest_permute u C U o b (Equiv.swap o i) (fun v => (z v).1)
    (fun v => if v = u then (Equiv.swap o i).symm (z v).1.2 else (z v).1.2) (by simp)
  unfold pull put pair
  rw [keep_prod]
  unfold position
  simp only [he,Equiv.swap_apply_left]
  split <;> simp

namespace Stage
variable [∀ v, Fintype (X v)] [Fintype B] {p k : ℕ} [NeZero p] {x y E : ℝ} {s : Stage V}

theorem Upper.focus {F : Arr (Out X m B) (ZMod p)} (h : s.Upper F x)
    (S : Finset V) (d : ∀ v, X v) :
    s.Upper (Arithmetic.focus S d F) x :=
  h.select (hold S d)

theorem Short.branch {C U : Arr X (ZMod p)} {F : Arr (PacketAt X B) (ZMod p)}
    (d : ∀ v, X v) (o : Fin m) (b : Bool)
    (ha : a ∈ S) (ht : t ∈ S) (hu : u ∈ S)
    (hf : s.Short k F x E) (hr : s.Upper (rest u C U o b) y) :
    s.Short k (focus S d (Arithmetic.branch a t u m C U b F))
      (x + y + Flat.Vleft (fun v : S => s.y v) * Real.log m) E := by
  classical
  let f (i : Fin m) (v : V) (z : Out X m B v) := position u o i v (hold S d v z)
  let w (i : Fin m) (v : V) (z : Out X m B v) : ZMod p := keep a t i v (hold S d v z)
  let K (i : Fin m) := pullK (f i) (w i)
  have hK (v : V) (hv : v ∉ S) (i : Fin m) : K i v = K o v := by
    have hva : v ≠ a := ne_of_mem_of_not_mem ha hv |>.symm
    have hvt : v ≠ t := ne_of_mem_of_not_mem ht hv |>.symm
    have hvu : v ≠ u := ne_of_mem_of_not_mem hu hv |>.symm
    funext z r
    simp [K, pullK, f, w, position, item, keep, hold, hv, hva,hvt,hvu,Function.comp_def]
  have h := (hf.attach hr).selector ⟨u,hu⟩ o K hK
  rw [Fintype.card_fin] at h
  convert h using 1
  funext z
  unfold focus Arithmetic.branch Arr
  rw [Finset.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [put_position a t u o]
  unfold K
  rw [act_pull]
  rfl

theorem branch_price {C U : Arr X ℤ} {F : Arr (PacketAt X B) (ZMod p)} {K : ℝ}
    (d : ∀ v, X v) (o : Fin m) (b : Bool) (ha : a ∈ S) (ht : t ∈ S) (hu : u ∈ S)
    (hn : U ≠ 0) (hk : 0 ≤ K) (hm : s.cost (marked m u C U) ≤ m*s.cost U + K)
    (hf : s.Short k F x E) :
    s.Short k (focus S d (branch a t u m (reduce p C) (reduce p U) b F))
      (x + ((m-1:ℕ)*s.cost U + K) + Flat.Vleft (fun v : S => s.y v) * Real.log m) E := by
  have : Nonempty V := ⟨u⟩
  apply Short.branch d o b ha ht hu hf
  rw [← reduce_rest]
  exact upper_reduce.mono (cost_rest u hn hk hm o b)

end Stage
end Singmaster.Arithmetic
