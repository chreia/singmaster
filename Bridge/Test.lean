module

public import Bridge.Branch

/-!
# Comparing the ideal and actual tests

The auxiliary packet is a diagonal between the two endpoints. An actual
test and two single-slot estimates are enough, for arbitrarily large
certificate primes after each fixed exponent.
-/

@[expose] public section
open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic.Stage

variable {V B D : Type} {X : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {s : Stage V} {p m n : ℕ} {a t u : V} {S : Finset V} {C U : Arr X ℤ}
    {E K W x e : ℝ}

def triple {Y : V → Type} {p : ℕ} (A F G : Arr Y (ZMod p)) :
    Fin 3 → Arr Y (ZMod p) := ![A,-F,-G]

omit [∀ v, DecidableEq (X v)] in
theorem three_letters [NeZero p] {A F G : Arr X (ZMod p)} {k : ℕ}
    (u : V) (hA : s.Short k A x E) (hF : s.Short k F x E)
    (hG : s.Short k G x E) :
    (A - F - G = ∑ i, triple A F G i) ∧
    ∀ i, s.Short k (triple A F G i) x E := by
  constructor
  · simp [triple, Fin.sum_univ_succ]
    abel
  intro i
  fin_cases i
  · exact hA
  · change s.Short k (-F) _ _
    simpa using hF.smul u (-1)
  · change s.Short k (-G) _ _
    simpa using hG.smul u (-1)

variable [Fintype B] [DecidableEq B] [Fintype D]

def leg (s : Stage V) (a t : V) (B : Type) [Fintype B] :=
  dist (s.y a) (s.y t) * Real.log (Fintype.card B)

def Tested (s : Stage V) (C U : Arr X ℤ) (m : ℕ) (a t u : V) (S : Finset V)
    (K x E : ℝ) (n p : ℕ) (J : D → Kernel X (PacketAt X B) (ZMod p)) : Prop :=
  LocalPair a t J ∧
  s.cost (marked m u C U) + dist (s.y a) (s.y t) * Real.log m +
    s.leg a t D ≤ x + s.leg a t B ∧
  ∃ e : ℝ, e + ((m-1 : ℕ)*s.cost U + K) +
      Flat.Vleft (fun v : S => s.y v) * Real.log m ≤ x + s.leg a t B ∧
    s.Short (2^n) (operate J (reduce p C) -
        pair (reduce p C) (reduce p (diag B {a,t}))) e (E * (1+n)) ∧
    s.Short (2^n) (operate J (reduce p U)) e (E * (1+n))

theorem Tested.gives [NeZero p] [Nonempty B] [Nonempty D]
    {J : D → Kernel X (PacketAt X B) (ZMod p)}
    (h : s.Tested C U m a t u S K x E n p J)
    (ha : a ∈ S) (ht : t ∈ S) (hu : u ∈ S) (hc : Reads S C) (hv : Reads S U)
    (hm : 0 < m) (hn : U ≠ 0) (hk : 0 ≤ K) (hE : 0 ≤ E)
    (hx : s.cost (marked m u C U) ≤ m*s.cost U + K) :
    ∃ L : Fin 3 → Arr (Out X m B) (ZMod p),
      pair (reduce p (ideal m {a,u,t} C U)) (reduce p (diag B {a,t})) = ∑ i, L i ∧
      ∀ i, s.Short (2^n) (L i) (x+s.cost (diag B {a,t})) (E*(1+n)) := by
  have : Nonempty V := ⟨u⟩
  obtain ⟨d,_⟩ := Function.ne_iff.mp hn
  let o : Fin m := ⟨0,hm⟩
  obtain ⟨hl,hy,e,he,hC,hU⟩ := h
  have hY := (upper_reduce (T := marked m u C U) (s := s) (p := p)).tested o
    (Classical.arbitrary D) hl
  rw [reduce_marked] at hY
  have heq : s.cost (diag B {a,t}) = s.leg a t B := cost_wire B a t
  rw [heq]
  unfold leg at hy
  have hA := ((hY.focus S d).short (2^n)).mono
    (b := x+s.leg a t B) (F := E*(1+n)) (by unfold leg; linarith) (by positivity)
  have hF := (branch_price d o true ha ht hu hn hk hx hC).mono he le_rfl
  have hG := (branch_price d o false ha ht hu hn hk hx hU).mono he le_rfl
  obtain ⟨hL,hpow⟩ := three_letters u hA hF hG
  refine ⟨_, ?_, hpow⟩
  rw [← hL,reduce_ideal, ← focus_ideal d (hc.reduce p) (hv.reduce p),decomposition a t u m J]
  rfl

/-- Neither the field nor either wire dimension has to be uniform in the
power cutoff. The initial word and its height estimate are fixed. -/
theorem test_positions (ha : a ∈ S) (ht : t ∈ S) (hu : u ∈ S)
    (hc : Reads S C) (hv : Reads S U) (hm : 0 < m)
    (hn : U ≠ 0) (hn' : C ≠ 0) (hk : 0 ≤ K) (hE : 0 ≤ E)
    (hg : Flat.Vleft s.y ≤ W) (hw : 0 < W)
    (hx : s.cost (marked m u C U) ≤ m*s.cost U + K)
    (hwit : ∀ n : ℕ, ∀ r : ℝ, ∃ p : ℕ, p.Prime ∧ r < Real.log p ∧
      ∃ (B D : Type) (_ : Fintype B) (_ : Fintype D) (_ : DecidableEq B)
        (_ : Nonempty B) (_ : Nonempty D) (J : D → Kernel X (PacketAt X B) (ZMod p)),
        s.Tested C U m a t u S K x E n p J) :
    s.cost (ideal m {a,u,t} C U) ≤ x + W*Real.log 3 := by
  have : Nonempty V := ⟨u⟩
  have h0 := ideal_ne (S := {a,u,t}) (by simp) hm hn' hn
  suffices s.cost (ideal m {a,u,t} C U) ≤ x + W*Real.log (Fintype.card (Fin 3)) by
    simpa using this
  apply test (Fin 3) h0 hg hw hE
  intro n r
  obtain ⟨q,hq,hr,B,D,hB,hD,hB',hB'',hD',J,hh⟩ := hwit n r
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨L,he,hp⟩ := hh.gives ha ht hu hc hv hm hn hk hE hx
  exact ⟨q,hq,hr,fun _ => B,inferInstance,diag B {a,t},L,aux_diag B (by simp),he,hp⟩

end Singmaster.Arithmetic.Stage
