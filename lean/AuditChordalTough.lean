module
public import ChordalTough.Example

/-! Independent audit. The theorem types are written out in full, so that a changed definition of
    `Target` or `Removable` would make this file fail. -/
@[expose] public section
namespace AuditChordalTough
open ChordalTough

/-- `Removable`, unfolded. -/
theorem audit_removable :
    ∀ (n : Nat) (G : Rel n), Simple G → Chordal G → Noncomplete G →
      ∀ p q : Nat, 0 < q → q < p → Tough G p q →
      ∃ x y, G x y ∧ Tough (deleteEdge G x y) p q :=
  removable_leaf_separator_edge

/-- `Target`, unfolded. -/
theorem audit_target :
    ∀ (n : Nat) (G : Rel n), Simple G → Chordal G →
      ∀ p q : Nat, 0 < q → q < p → ¬ MinimallyTough G p q :=
  no_minimally_tough_chordal_above_one

/-- `Target` down to the primitive notions `Reach` and `AtLeast`. -/
theorem audit_target_unfolded :
    ∀ (n : Nat) (G : Fin n → Fin n → Prop),
      ((∀ v, ¬ G v v) ∧ (∀ v w, G v w → G w v)) →
      (¬ ∃ (k : Nat) (_ : 4 ≤ k) (v : Fin k → Fin n), (∀ i j, v i = v j → i = j) ∧
        (∀ i j, G (v i) (v j) ↔ ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val))) →
      ∀ p q : Nat, 0 < q → q < p →
      ¬ ((∃ v w, v ≠ w ∧ ¬ G v w) ∧
        (∀ X : List (Fin n), X.Nodup → ∀ k, 2 ≤ k → AtLeast G X k → p * k ≤ q * X.length) ∧
        (∃ X : List (Fin n), X.Nodup ∧ ∃ k, 2 ≤ k ∧ AtLeast G X k ∧ p * k = q * X.length) ∧
        ∀ x y, G x y → ¬ ∀ X : List (Fin n), X.Nodup → ∀ k, 2 ≤ k →
          AtLeast (fun u v => G u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) X k →
          p * k ≤ q * X.length) :=
  no_minimally_tough_chordal_above_one

/-- The statement for an arbitrary clique tree with its leaf separator. -/
theorem audit_leaf (n : Nat) (G : Rel n) (hs : Simple G) (hn : Noncomplete G) (p q : Nat)
    (hq : 0 < q) (hpq : q < p) (ht : Tough G p q) (T : Tree G (fun _ => True)) :
    ∃ i x y, (T.node i ∧ i ≠ T.root ∧ ∀ c, T.node c → c ≠ T.root → T.par c ≠ i) ∧
      (T.Q i x ∧ T.Q (T.par i) x) ∧ (T.Q i y ∧ T.Q (T.par i) y) ∧ x ≠ y ∧ G x y ∧
      Tough (deleteEdge G x y) p q :=
  leaf_separator_edge hs hn hq hpq ht T

/-- The ordered field hypotheses are satisfiable: they hold for the rational numbers. -/
theorem audit_field_rat (n : Nat) (G : Rel n) (hs : Simple G) (hc : Chordal G) (t : Rat)
    (ht : 1 < t) : ¬ IsMinimallyTough G t :=
  no_minimally_tough_chordal_field hs hc t ht

end AuditChordalTough

#print axioms ChordalTough.removable_leaf_separator_edge
#print axioms ChordalTough.no_minimally_tough_chordal_above_one
#print axioms ChordalTough.leaf_separator_edge
#print axioms ChordalTough.clique_tree_exists
#print axioms ChordalTough.not_minimallyTough
#print axioms ChordalTough.ratio_attained
#print axioms ChordalTough.toughness_preserved
#print axioms ChordalTough.no_minimally_tough_chordal_field
#print axioms ChordalTough.Tree.bag_maximal
#print axioms ChordalTough.Tree.maximal_bag
#print axioms ChordalTough.hypotheses_satisfiable
#print axioms AuditChordalTough.audit_removable
#print axioms AuditChordalTough.audit_target
#print axioms AuditChordalTough.audit_target_unfolded
#print axioms AuditChordalTough.audit_leaf
#print axioms AuditChordalTough.audit_field_rat
