import Lean

namespace CausalHoare

structure Diamond where
  id : Nat
  depth : Nat

def Nested (d1 d2 : Diamond) : Prop :=
  d1.depth ≤ d2.depth

structure TransitionSystem where
  State : Type
  step : Diamond → State → State → Prop
  mono : ∀ d1 d2 s t, Nested d1 d2 → step d1 s t → step d2 s t

def HoareTriple (T : TransitionSystem) (d : Diamond) (P Q : T.State → Prop) : Prop :=
  ∀ s t, P s → T.step d s t → Q t

theorem hoare_consequence (T : TransitionSystem) (d : Diamond)
    (P P' Q Q' : T.State → Prop)
    (hP : ∀ s, P' s → P s) (hQ : ∀ t, Q t → Q' t)
    (hT : HoareTriple T d P Q) : HoareTriple T d P' Q' := by
  intro s t hps hst
  exact hQ t (hT s t (hP s hps) hst)

theorem hoare_shrink_diamond (T : TransitionSystem) (d1 d2 : Diamond)
    (P Q : T.State → Prop)
    (hn : Nested d1 d2) (hT : HoareTriple T d2 P Q) : HoareTriple T d1 P Q := by
  intro s t hps hst
  exact hT s t hps (T.mono d1 d2 s t hn hst)

end CausalHoare
